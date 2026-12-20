import { Resolver } from "node:dns/promises";
import { readFileSync } from "node:fs";
import http from "node:http";
import https from "node:https";
import { networkInterfaces } from "node:os";
import tls from "node:tls";

const config = JSON.parse(readFileSync("/viewer-proxy/config.json", "utf8"));
const { login, hostname } = config;
const preferred =
  config.preferredUpstream &&
  typeof config.preferredUpstream.hostname === "string" &&
  config.preferredUpstream.hostname &&
  Number.isInteger(config.preferredUpstream.port) &&
  config.preferredUpstream.port > 0
    ? {
        hostname: config.preferredUpstream.hostname.replace(/\.+$/, "").toLowerCase(),
        port: config.preferredUpstream.port,
      }
    : null;

const origin = "https://" + hostname;
const viewerSocket = "/run-viewer/viewer-18766.sock";
const mounts = new Set([
  "polish-space",
  "polish-space-ja",
  "polish-space-part1-ja",
  "polish-space-ch1",
  "operational-probability",
  "operational-probability-ja",
]);
const endpoints = new Set(["/", "/events", "/viewer-version", "/projects.json", "/.well-known/ai-catalog.json"]);
const target =
  /^(?:polish-space\/build\/polish-space-book|polish-space-ja\/build\/polish-space-book-ja|polish-space-part1-ja\/build\/polish-space-part1-ja|operational-probability\/build\/operational-probability-book|operational-probability-ja\/build\/operational-probability-book-ja)(?:-layout-(?:default|a4|a5|b5|b6)-(?:default|10|11|12)pt)?-(?:debug|preview-[A-Za-z0-9_-]+)(?:-dark)?\.pdf$/;

// Query Tailscale's local MagicDNS (100.100.100.100) directly so container
// `/etc/resolv.conf` rewrites by Docker never break `.ts.net` lookups.
const magicDns = new Resolver();
magicDns.setServers(["100.100.100.100"]);

const preferredAgent = new https.Agent({ keepAlive: true, maxSockets: 32, timeout: 30000 });
const activeSse = new Set(); // { upstream: "preferred" | "local", close: () => void }
const activeWs = new Set(); // { upstream: "preferred" | "local", close: () => void }

let cachedIp = { ip: null, expiresAt: 0 };
let health = { healthy: false, checkedAt: 0, inflight: null };
const PROBE_TIMEOUT_MS = 350;
const HEALTH_TTL_UP_MS = 2000;
const HEALTH_TTL_DOWN_MS = 2500;

async function resolvePreferredIp(force = false) {
  if (!preferred) return null;
  const now = Date.now();
  if (!force && cachedIp.ip && now < cachedIp.expiresAt) return cachedIp.ip;
  const ips = await magicDns.resolve4(preferred.hostname);
  if (!ips.length) throw new Error(`no IPv4 for ${preferred.hostname}`);
  cachedIp = { ip: ips[0], expiresAt: now + 60000 };
  return cachedIp.ip;
}

function preferredHostHeader() {
  if (!preferred) return "";
  return preferred.port === 443 ? preferred.hostname : `${preferred.hostname}:${preferred.port}`;
}

function preferredOriginHeader() {
  return `https://${preferredHostHeader()}`;
}

function switchStreamsIfNeeded(nextHealthy) {
  const expected = nextHealthy ? "preferred" : "local";
  for (const entry of [...activeSse]) {
    if (entry.upstream !== expected) entry.close();
  }
  for (const entry of [...activeWs]) {
    if (entry.upstream !== expected) entry.close();
  }
}

async function probePreferred(force = false) {
  if (!preferred) return false;
  const now = Date.now();
  const ttl = health.healthy ? HEALTH_TTL_UP_MS : HEALTH_TTL_DOWN_MS;
  if (!force && now - health.checkedAt < ttl) return health.healthy;
  if (health.inflight) return health.inflight;

  health.inflight = (async () => {
    let ok = false;
    try {
      const ip = await resolvePreferredIp();
      ok = await new Promise((resolve) => {
        const req = https.request(
          {
            host: ip,
            port: preferred.port,
            servername: preferred.hostname,
            path: "/viewer-version",
            method: "GET",
            agent: preferredAgent,
            headers: { host: preferredHostHeader() },
            timeout: PROBE_TIMEOUT_MS,
          },
          (res) => {
            res.resume();
            resolve(res.statusCode === 200);
          },
        );
        const timer = setTimeout(() => {
          req.destroy();
          resolve(false);
        }, PROBE_TIMEOUT_MS);
        req.on("timeout", () => {
          req.destroy();
          resolve(false);
        });
        req.on("error", () => resolve(false));
        req.on("close", () => clearTimeout(timer));
        req.end();
      });
    } catch {
      cachedIp = { ip: null, expiresAt: 0 };
      ok = false;
    }
    const changed = ok !== health.healthy;
    health.healthy = ok;
    health.checkedAt = Date.now();
    health.inflight = null;
    if (changed) switchStreamsIfNeeded(ok);
    return ok;
  })();
  return health.inflight;
}

// While at least one live SSE tab is connected, periodically check whether the
// preferred laptop viewer came online or went to sleep so open tabs switch over
// automatically without polling when idle.
setInterval(() => {
  if (preferred && (activeSse.size > 0 || activeWs.size > 0)) {
    probePreferred(true).catch(() => {});
  }
}, 3000).unref();

function copyForwardHeaders(req, hostHeader, originHeader, body) {
  const headers = { host: hostHeader };
  for (const name of ["accept", "accept-encoding", "range", "if-none-match", "if-modified-since"]) {
    if (req.headers[name] !== undefined) headers[name] = req.headers[name];
  }
  if (originHeader) headers.origin = originHeader;
  if (body !== null) {
    headers["content-type"] = "application/json";
    headers["content-length"] = Buffer.byteLength(body);
  }
  return headers;
}

function pipeReply(req, res, reply, upstreamLabel) {
  const isSse = (req.url ?? "").split("?", 1)[0] === "/events";
  res.writeHead(reply.statusCode, {
    ...reply.headers,
    "x-viewer-upstream": upstreamLabel === "preferred" ? preferred.hostname.split(".")[0] : "saya",
    "referrer-policy": "no-referrer",
    "cache-control": "private, no-cache",
  });
  let sseRecord = null;
  if (isSse && reply.statusCode === 200) {
    sseRecord = {
      upstream: upstreamLabel,
      close: () => {
        activeSse.delete(sseRecord);
        try {
          if (!res.writableEnded) {
            res.write('event: watch\ndata: {"path":"manifest.json"}\n\n');
            res.end();
          }
        } catch {
          res.destroy();
        }
        reply.destroy();
      },
    };
    activeSse.add(sseRecord);
    res.on("close", () => activeSse.delete(sseRecord));
  }
  reply.on("error", () => res.destroy());
  reply.pipe(res);
}

function forwardLocal(req, res, body = null) {
  const headers = copyForwardHeaders(req, "127.0.0.1:18766", null, body);
  const upstream = http.request({ socketPath: viewerSocket, path: req.url, method: req.method, headers }, (reply) => {
    pipeReply(req, res, reply, "local");
  });
  res.on("close", () => upstream.destroy());
  upstream.on("error", () => {
    if (res.headersSent) res.destroy();
    else res.writeHead(502).end("Book viewer is starting");
  });
  upstream.end(body);
}

async function forward(req, res, body = null) {
  const usePreferred = await probePreferred();
  if (!usePreferred) return forwardLocal(req, res, body);

  let ip;
  try {
    ip = await resolvePreferredIp();
  } catch {
    health.healthy = false;
    health.checkedAt = Date.now();
    return forwardLocal(req, res, body);
  }

  const headers = copyForwardHeaders(
    req,
    preferredHostHeader(),
    req.headers.origin ? preferredOriginHeader() : null,
    body,
  );
  let settled = false;
  const fallback = () => {
    if (settled || res.headersSent) return false;
    settled = true;
    health.healthy = false;
    health.checkedAt = Date.now();
    switchStreamsIfNeeded(false);
    forwardLocal(req, res, body);
    return true;
  };

  const upstream = https.request(
    {
      host: ip,
      port: preferred.port,
      servername: preferred.hostname,
      path: req.url,
      method: req.method,
      agent: preferredAgent,
      headers,
    },
    (reply) => {
      // If `tailscale serve` on sophia returns 502 because the local viewer just
      // stopped, fall back transparently to saya's local viewer container.
      if (reply.statusCode === 502 || reply.statusCode === 503 || reply.statusCode === 504) {
        reply.resume();
        if (fallback()) return;
      }
      settled = true;
      clearTimeout(connectTimer);
      pipeReply(req, res, reply, "preferred");
    },
  );

  const connectTimer = setTimeout(() => {
    if (!settled) {
      upstream.destroy();
      fallback();
    }
  }, 600);

  res.on("close", () => {
    clearTimeout(connectTimer);
    if (settled) upstream.destroy();
  });
  upstream.on("error", () => {
    clearTimeout(connectTimer);
    if (!fallback() && res.headersSent) res.destroy();
  });
  upstream.end(body);
}

function authorized(req, address) {
  // Serve dials this node's own Tailscale address locally. Remote peers reaching
  // this port directly cannot authenticate by supplying identity headers.
  return (
    req.socket.remoteAddress === address &&
    req.headers.host === hostname &&
    req.headers["tailscale-user-login"] === login &&
    (!req.headers.origin || req.headers.origin === origin)
  );
}

function bridgeWebSocket(client, reject, upstreamReq, upstreamLabel) {
  let wsRecord = null;
  client.once("close", () => {
    if (wsRecord) activeWs.delete(wsRecord);
    upstreamReq.destroy();
  });
  upstreamReq.on("error", () => reject("502 Bad Gateway"));
  upstreamReq.on("response", (reply) => {
    reply.resume();
    reject(reply.statusCode === 404 ? "404 Not Found" : "502 Bad Gateway");
  });
  upstreamReq.on("upgrade", (reply, socket, initial) => {
    const accept = reply.headers["sec-websocket-accept"];
    if (client.destroyed || reply.statusCode !== 101 || !accept) {
      socket.destroy();
      return reject("502 Bad Gateway");
    }
    wsRecord = {
      upstream: upstreamLabel,
      close: () => {
        activeWs.delete(wsRecord);
        socket.destroy();
        client.destroy();
      },
    };
    activeWs.add(wsRecord);
    socket.on("error", () => client.destroy());
    socket.once("close", () => {
      activeWs.delete(wsRecord);
      client.destroy();
    });
    client.once("close", () => {
      activeWs.delete(wsRecord);
      socket.destroy();
    });
    client.write(
      `HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${accept}\r\n\r\n`,
    );
    // The first frame often arrives in the same packet as the handshake.
    if (initial.length) client.write(initial);
    socket.pipe(client).pipe(socket);
  });
  upstreamReq.end();
}

async function upgradeLog(req, client, head, address) {
  client.on("error", () => client.destroy());
  const reject = (status) => {
    if (!client.destroyed) client.end(`HTTP/1.1 ${status}\r\nConnection: close\r\n\r\n`);
  };
  if (!authorized(req, address) || req.headers.origin !== origin) return reject("403 Forbidden");
  const match = /^\/build\/log\?dir=([a-z0-9-]+)$/.exec(req.url);
  if (!match || !mounts.has(match[1])) return reject("404 Not Found");
  const key = req.headers["sec-websocket-key"];
  if (
    req.method !== "GET" ||
    req.headers.upgrade?.toLowerCase() !== "websocket" ||
    req.headers["sec-websocket-version"] !== "13" ||
    typeof key !== "string" ||
    !/^[A-Za-z0-9+/]{22}==$/.test(key) ||
    head.length
  ) {
    return reject("400 Bad Request");
  }

  if (await probePreferred()) {
    try {
      const ip = await resolvePreferredIp();
      const upstream = https.request({
        host: ip,
        port: preferred.port,
        servername: preferred.hostname,
        path: req.url,
        createConnection: (opts, cb) => tls.connect({ ...opts, servername: preferred.hostname }, cb),
        headers: {
          host: preferredHostHeader(),
          origin: preferredOriginHeader(),
          connection: "Upgrade",
          upgrade: "websocket",
          "sec-websocket-key": key,
          "sec-websocket-version": "13",
        },
      });
      return bridgeWebSocket(client, reject, upstream, "preferred");
    } catch {
      // Fall through to local socket if preferred resolution fails.
    }
  }

  // Reconstruct only the log handshake. Never forward identity headers,
  // cookies or extension offers to the loopback viewer.
  const upstream = http.request({
    socketPath: viewerSocket,
    path: req.url,
    headers: {
      host: "127.0.0.1:18766",
      connection: "Upgrade",
      upgrade: "websocket",
      "sec-websocket-key": key,
      "sec-websocket-version": "13",
    },
  });
  bridgeWebSocket(client, reject, upstream, "local");
}

async function request(req, res, address) {
  if (!authorized(req, address)) return res.writeHead(403).end();
  const path = decodeURIComponent(req.url.split("?", 1)[0]);
  if (req.method === "POST" && path === "/build/select") {
    if (req.headers.origin !== origin || req.headers["content-type"] !== "application/json")
      return res.writeHead(403).end();
    let size = 0;
    const chunks = [];
    for await (const chunk of req) {
      size += chunk.length;
      if (size > 8192) return res.writeHead(413).end();
      chunks.push(chunk);
    }
    let pdf;
    try {
      pdf = JSON.parse(Buffer.concat(chunks)).pdf;
    } catch {
      return res.writeHead(400).end();
    }
    if (typeof pdf !== "string" || !target.test(pdf)) return res.writeHead(400).end();
    return forward(req, res, JSON.stringify({ pdf }));
  }
  if (req.method !== "GET" && req.method !== "HEAD") return res.writeHead(405).end();
  const parts = path.split("/");
  const forbidden = parts.some((part) => part.startsWith(".") || ["server", "node_modules", "e2e"].includes(part));
  if (!endpoints.has(path) && (!mounts.has(parts[1]) || forbidden || path.includes("\\")))
    return res.writeHead(404).end();
  return forward(req, res);
}

const addresses = (networkInterfaces().tailscale0 ?? []).filter(({ address }) => !address.startsWith("fe80:"));
if (addresses.length === 0) throw new Error("No Tailscale interface address");
for (const { address, family } of addresses) {
  const server = http.createServer((req, res) => {
    request(req, res, address).catch(() => {
      if (res.headersSent) res.destroy();
      else res.writeHead(400).end();
    });
  });
  server.on("upgrade", (req, socket, head) => {
    upgradeLog(req, socket, head, address).catch(() => socket.destroy());
  });
  server.listen({ host: address, port: 8765, ipv6Only: family === "IPv6" });
}
