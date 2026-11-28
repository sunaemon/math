// Request provenance checks for the formalization viewer's bridge.
//
// Only the listening address is trusted: loopback names for the default local
// server, or the explicitly configured IP or DNS name for a VPN listener. When
// the server is bound to loopback behind a local `tailscale serve` HTTPS proxy,
// requests bearing the machine's MagicDNS Host and the owner's
// `Tailscale-User-Login` identity header are also trusted (Funnel requests are
// always rejected). An Origin, when present, must match Host exactly, including
// the port.

import type { IncomingHttpHeaders } from "node:http";
import { isIP } from "node:net";

export interface TailscaleServeTrust {
  hostname: string;
  port: number;
  login: string;
}

function splitHostPort(value: string | undefined): [string | null, string | null] {
  const host = (value ?? "").trim();
  if (!host) return [null, null];
  if (host.startsWith("[")) {
    const end = host.indexOf("]");
    if (end < 0) return [null, null];
    const rest = host.slice(end + 1);
    let port: string | null = null;
    if (rest.startsWith(":")) {
      port = rest.slice(1);
      if (!/^\d+$/.test(port)) return [null, null];
    } else if (rest) {
      return [null, null];
    }
    return [host.slice(1, end).toLowerCase(), port];
  }
  const colons = (host.match(/:/g) ?? []).length;
  if (colons === 1) {
    const idx = host.lastIndexOf(":");
    const name = host.slice(0, idx);
    const port = host.slice(idx + 1);
    if (!/^\d+$/.test(port)) return [null, null];
    return [name.replace(/\.+$/, "").toLowerCase(), port];
  }
  if (host.includes(":")) {
    // Raw IPv6 literals are not valid HTTP Host syntax with a port, but
    // accepting loopback-only raw literals keeps the helper conservative.
    return [host.toLowerCase(), null];
  }
  return [host.replace(/\.+$/, "").toLowerCase(), null];
}

function hostWithoutPort(value: string | undefined): string | null {
  return splitHostPort(value)[0];
}

function isLoopbackAddress(host: string): boolean {
  const kind = isIP(host);
  if (kind === 4) return host.split(".")[0] === "127";
  if (kind === 6) {
    const normalized = host.toLowerCase();
    return normalized === "::1" || normalized === "0:0:0:0:0:0:0:1";
  }
  return false;
}

// A bare hostname (no port) is loopback when it is "localhost" or a loopback IP.
function isLoopbackName(name: string): boolean {
  return name === "localhost" || isLoopbackAddress(name);
}

function isLoopbackHost(value: string | undefined): boolean {
  const host = hostWithoutPort(value);
  return host !== null && isLoopbackName(host);
}

function originMatchesHost(origin: string, host: string): boolean {
  if (!origin) return true;
  let parsed: URL;
  try {
    parsed = new URL(origin);
  } catch {
    return false;
  }
  const scheme = parsed.protocol.replace(/:$/, "");
  if ((scheme !== "http" && scheme !== "https") || !parsed.hostname) return false;
  const originHost = parsed.hostname
    .replace(/^\[|\]$/g, "")
    .replace(/\.+$/, "")
    .toLowerCase();
  const [hostName, hostPort] = splitHostPort(host);
  if (hostName === null) return false;
  // URL.port is "" when absent or default; Python's urlparse(...).port is None.
  const originPort = parsed.port === "" ? null : parsed.port;
  return (
    originHost === hostName &&
    ((originPort === null && hostPort === null) || (originPort !== null && originPort === hostPort))
  );
}

function headerString(headers: IncomingHttpHeaders | undefined, name: string): string {
  const raw = headers?.[name];
  const val = Array.isArray(raw) ? raw[0] : raw;
  return typeof val === "string" ? val.trim() : "";
}

function isTrustedTailscaleServe(
  host: string | undefined,
  origin: string | undefined,
  headers: IncomingHttpHeaders | undefined,
  ts: TailscaleServeTrust,
): boolean {
  if (headerString(headers, "tailscale-funnel-request") !== "") return false;
  const userLogin = headerString(headers, "tailscale-user-login").toLowerCase();
  if (!userLogin || userLogin !== ts.login.trim().toLowerCase()) return false;

  const expectedHost = ts.hostname.trim().replace(/\.+$/, "").toLowerCase();
  const expectedPort = ts.port === 443 ? null : String(ts.port);
  const candidateHost = headerString(headers, "x-forwarded-host") || (host ?? "");
  const [hostName, hostPort] = splitHostPort(candidateHost);
  if (hostName !== expectedHost || hostPort !== expectedPort) return false;

  if (!origin) return true;
  const canonicalHostHeader = expectedPort ? `${expectedHost}:${expectedPort}` : expectedHost;
  return origin.toLowerCase().startsWith("https://") && originMatchesHost(origin, canonicalHostHeader);
}

export function isTrustedRequest(
  host: string | undefined,
  origin: string | undefined,
  bindHost = "127.0.0.1",
  headers?: IncomingHttpHeaders,
  tailscale?: TailscaleServeTrust | null,
): boolean {
  const configuredHost = bindHost.trim().replace(/\.+$/, "").toLowerCase();
  if (isLoopbackName(configuredHost) && tailscale && isTrustedTailscaleServe(host, origin, headers, tailscale)) {
    return true;
  }
  const trustedHost = isLoopbackName(configuredHost)
    ? isLoopbackHost(host)
    : configuredHost !== "" && hostWithoutPort(host) === configuredHost;
  return trustedHost && originMatchesHost(origin ?? "", host ?? "");
}
