#!/usr/bin/env python3
"""Serve the dashboard and Pi transcripts over HTTP."""

import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import re
import stat

ROOT = Path(__file__).resolve().parent.parent
NAME = r"[A-Za-z0-9_-]{1,160}"
TRANSCRIPT = re.compile(rf"/transcripts/({NAME})/({NAME})\.jsonl")
SUMMARY = re.compile(rf"/artifacts/{NAME}/run\.json")
RANGE = re.compile(r"bytes=(\d{1,20})-(\d{0,20})")
FILES = {
    "/": ("index.html", "text/html; charset=utf-8"),
    "/index.html": ("index.html", "text/html; charset=utf-8"),
    "/dashboard.css": ("dashboard.css", "text/css; charset=utf-8"),
    "/dashboard.js": ("dashboard.js", "text/javascript; charset=utf-8"),
    "/transcripts.js": ("transcripts.js", "text/javascript; charset=utf-8"),
}


class Dashboard(BaseHTTPRequestHandler):
    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Expose-Headers", "Content-Range, Accept-Ranges")
        self.send_header("Content-Security-Policy", "default-src 'none'; script-src 'self'; style-src 'self'; "
                         "connect-src 'self'; base-uri 'none'")
        super().end_headers()

    def do_HEAD(self):
        self.serve(head=True)

    def do_GET(self):
        self.serve(head=False)

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Range")
        self.end_headers()

    def serve(self, head):
        path = self.path.partition("?")[0]
        if path == "/transcripts/status.json":
            content = b'{"version":1}\n'
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(content)))
            self.end_headers()
            if not head:
                self.wfile.write(content)
            return
        log = TRANSCRIPT.fullmatch(path)
        if log:
            run_id, problem = log.groups()
            self.file(ROOT / ".run-private" / run_id / problem / "pi.jsonl", "application/x-ndjson",
                      head=head, ranges=True, download=f"{problem}.jsonl")
        elif path in FILES:
            name, mime = FILES[path]
            self.file(ROOT / name, mime, head=head)
        elif path == "/artifacts/index.json" or SUMMARY.fullmatch(path):
            self.file(ROOT / path.lstrip("/"), "application/json", head=head)
        else:
            self.send_error(404)

    def file(self, path, mime, *, head, ranges=False, download=None):
        try:
            # Only serve the exact regular file, not a symlink to another file.
            if path.resolve(strict=True) != path:
                raise FileNotFoundError
            f = os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb")
        except (OSError, RuntimeError):
            self.send_error(404)
            return
        with f:
            info = os.fstat(f.fileno())
            if not stat.S_ISREG(info.st_mode):
                self.send_error(404)
                return
            size = info.st_size
            start, end = 0, size - 1
            header = self.headers.get("Range") if ranges else None
            if header:
                match = RANGE.fullmatch(header)
                if not match:
                    self.send_error(400, "Expected a single start-end byte range")
                    return
                start = int(match[1])
                end = min(end, int(match[2])) if match[2] else end
                if start > end:
                    self.send_response(416)
                    self.send_header("Content-Range", f"bytes */{size}")
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
            self.send_response(206 if header else 200)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(end - start + 1))
            if ranges:
                self.send_header("Accept-Ranges", "bytes")
            if header:
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            elif download:
                self.send_header("Content-Disposition", f'attachment; filename="{download}"')
            self.end_headers()
            if not head:
                f.seek(start)
                remaining = end - start + 1
                try:
                    while remaining:
                        chunk = f.read(min(65536, remaining))
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                        remaining -= len(chunk)
                except (BrokenPipeError, ConnectionResetError):
                    pass

    def log_request(self, code="-", size="-"):
        # Polling transcripts once a second needn't flood the terminal.
        if code not in (200, 206, 416) and not self.path.startswith("/transcripts/"):
            super().log_request(code, size)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=8000)
    parser.add_argument("--bind", default="0.0.0.0", help="listen address (default: all IPv4 interfaces)")
    args = parser.parse_args()
    with ThreadingHTTPServer((args.bind, args.port), Dashboard) as server:
        print(f"Listening on {args.bind}:{server.server_port} (no authentication).\n"
              f"Open http://{('127.0.0.1' if args.bind == '0.0.0.0' else args.bind)}:{server.server_port}/ "
              "or use the server hostname remotely.", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
