// Optional local `tailscale serve` auto-discovery and registration for the
// loopback-bound formalization viewer.
//
// Keeps the HTTP server bound strictly to loopback (`127.0.0.1`) while allowing
// tailnet-only HTTPS access from smartphones (or a peer `tailnet-viewer` proxy
// such as `saya`) authenticated by `Tailscale-User-Login`. Never touches
// existing handlers on other ports (e.g. `:443`) and never runs for ephemeral
// test ports (`BOOKLINK_VIEWER_PORT=0`).

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import type { TailscaleServeTrust } from "./request-trust.ts";

export interface TailscaleServeSetup extends TailscaleServeTrust {
  baseUrl: string;
}

const CANDIDATE_BINS = [
  "/opt/homebrew/bin/tailscale",
  "/usr/local/bin/tailscale",
  "/usr/bin/tailscale",
  "/Applications/Tailscale.app/Contents/MacOS/Tailscale",
];

function findTailscaleBin(): string | null {
  for (const bin of CANDIDATE_BINS) {
    try {
      if (fs.existsSync(bin)) return bin;
    } catch {
      // Ignore inaccessible candidate paths.
    }
  }
  return "tailscale";
}

function isLoopbackBind(host: string): boolean {
  const h = host.trim().toLowerCase();
  return h === "127.0.0.1" || h === "localhost" || h === "::1";
}

export function configureLocalTailscaleServe(
  bindHost: string,
  requestedPort: number,
  boundPort: number,
  log: (msg: string) => void = () => {},
): TailscaleServeSetup | null {
  const flag = (process.env.BOOKLINK_TAILSCALE ?? "1").trim().toLowerCase();
  if (["0", "false", "no", "off"].includes(flag)) return null;
  // Ephemeral test runs (`BOOKLINK_VIEWER_PORT=0`) and non-loopback binds never
  // inspect or mutate the machine's persistent `tailscale serve` table.
  if (requestedPort <= 0 || boundPort <= 0 || !isLoopbackBind(bindHost)) return null;

  const bin = findTailscaleBin();
  if (!bin) return null;

  let statusRaw: string;
  try {
    statusRaw = execFileSync(bin, ["status", "--json"], {
      encoding: "utf8",
      timeout: 1500,
      stdio: ["ignore", "pipe", "ignore"],
    });
  } catch {
    return null;
  }

  let hostname = "";
  let login = "";
  try {
    const status = JSON.parse(statusRaw) as {
      BackendState?: unknown;
      Self?: { DNSName?: unknown; UserID?: unknown };
      User?: Record<string, { LoginName?: unknown }>;
    };
    if (status.BackendState !== "Running") return null;
    const dnsName = typeof status.Self?.DNSName === "string" ? status.Self.DNSName.replace(/\.+$/, "") : "";
    const uid = status.Self?.UserID !== undefined ? String(status.Self.UserID) : "";
    const loginName = uid && status.User?.[uid]?.LoginName;
    if (!dnsName || typeof loginName !== "string" || !loginName) return null;
    hostname = dnsName;
    login = loginName;
  } catch {
    return null;
  }

  const parsedHttpsPort = Number.parseInt(process.env.BOOKLINK_TAILSCALE_HTTPS_PORT ?? "", 10);
  const httpsPort = Number.isFinite(parsedHttpsPort) && parsedHttpsPort > 0 ? parsedHttpsPort : boundPort;
  const hostPortKey = `${hostname}:${httpsPort}`;
  const expectedUpstream = `http://127.0.0.1:${boundPort}`;

  let serveStatus: {
    Web?: Record<string, { Handlers?: Record<string, { Proxy?: unknown }> }>;
    AllowFunnel?: Record<string, unknown>;
  } = {};
  try {
    const serveRaw = execFileSync(bin, ["serve", "status", "--json"], {
      encoding: "utf8",
      timeout: 1500,
      stdio: ["ignore", "pipe", "ignore"],
    });
    serveStatus = (JSON.parse(serveRaw || "{}") ?? {}) as typeof serveStatus;
  } catch {
    return null;
  }

  if (serveStatus.AllowFunnel?.[hostPortKey]) {
    log(`[viewer] Tailscale Funnel is enabled on ${hostPortKey}; refusing Tailscale Serve trust.`);
    return null;
  }

  const existingHandlers = serveStatus.Web?.[hostPortKey]?.Handlers;
  const rootProxy =
    typeof existingHandlers?.["/"]?.Proxy === "string" ? existingHandlers["/"].Proxy.replace(/\/+$/, "") : "";

  if (rootProxy !== expectedUpstream) {
    if (existingHandlers && Object.keys(existingHandlers).length > 0) {
      log(
        `[viewer] Tailscale Serve ${hostPortKey} already points to ${rootProxy || "another handler"}; leaving it untouched.`,
      );
      return null;
    }
    const allowAutoRegister =
      boundPort === 8765 || flag === "force" || Boolean(process.env.BOOKLINK_TAILSCALE_HTTPS_PORT);
    if (!allowAutoRegister) return null;
    try {
      execFileSync(bin, ["serve", "--bg", `--https=${httpsPort}`, expectedUpstream], {
        encoding: "utf8",
        timeout: 4000,
        stdio: ["ignore", "ignore", "pipe"],
      });
    } catch (err) {
      log(`[viewer] Could not configure tailscale serve on --https=${httpsPort}: ${(err as Error).message}`);
      return null;
    }
  }

  const baseUrl = httpsPort === 443 ? `https://${hostname}` : `https://${hostname}:${httpsPort}`;
  return { hostname, port: httpsPort, login, baseUrl };
}
