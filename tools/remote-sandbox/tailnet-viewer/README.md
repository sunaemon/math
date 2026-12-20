# Book viewer on a Tailscale host

Run an always-on fallback viewer on the Linux host (`saya`) while transparently
forwarding to your laptop's live viewer (`sophia`) whenever it is awake and
running `make formalization-viewer`.

## Architecture

1. **Single bookmark URL (`https://<saya-magicdns>/`)**: The always-on Linux
   host terminates HTTPS via Tailscale Serve and authenticates the host owner's
   `Tailscale-User-Login` in `proxy.mjs`.
2. **Automatic live-laptop preference (`sophia`)**: When `make formalization-viewer`
   runs on `sophia`, it binds to `127.0.0.1:8765` and registers a tailnet-only
   HTTPS handler at `https://<sophia-magicdns>:8765/` (leaving `:443` untouched).
   `saya`'s `proxy.mjs` probes `https://<sophia-magicdns>:8765/viewer-version`
   over Tailscale TLS and transparently forwards HTTP, SSE (`/events`), and
   build-log WebSocket requests to `sophia` (`X-Viewer-Upstream: sophia`), so
   ~200–410 ms live section edits stream straight to smartphones and tablets.
3. **Zero-downtime fallback when the laptop lid is closed**: When `sophia`'s
   viewer stops or the laptop sleeps, `saya`'s `proxy.mjs` immediately falls back
   to `saya`'s own network-isolated Docker viewer (`X-Viewer-Upstream: saya`),
   handing over open SSE streams automatically when `sophia` comes online or
   goes offline.

## First deployment on the always-on host

1. From the main checkout, run `make remote-sync HOST=<ssh-host>` to copy the
   repository to the remote build workspace. Set up the remote build
   environment and start the ordinary remote viewer once if its tools have
   not yet been provisioned.
2. On the remote host, check `tailscale serve status`. The HTTPS handler at
   `/` must be tailnet-only and point to
   `http://<this-host-magicdns-name>:8765/`. If a handler already serves a
   different application, leave it in place and coordinate before moving it.
3. On the remote host, from the synced
   `~/.cache/math-remote-sandbox/<checkout-name>/workspace`, run
   `bash tools/remote-sandbox/tailnet-viewer/deploy.sh`.

To update an existing deployment's proxy configuration and forwarding code after
`make remote-sync HOST=<ssh-host>`, run:

```sh
bash tools/remote-sandbox/tailnet-viewer/deploy.sh --update-proxy
```

`deploy.sh` auto-detects a same-owner Tailscale peer named `sophia` (or
`sophie`) on port `8765` as `preferredUpstream`; override with
`PREFERRED_VIEWER_HOST=<dns-name>` / `PREFERRED_VIEWER_PORT=<port>` or disable
with `PREFERRED_VIEWER_HOST=none`.

Docker restarts both containers (`math-private-tailnet-viewer` and
`math-private-tailnet-proxy`) when Docker starts. Run `make remote-sync HOST=<ssh-host>`
periodically (and `docker restart math-private-tailnet-viewer` when viewer
server code changes) to refresh the offline fallback snapshot on `saya`.
