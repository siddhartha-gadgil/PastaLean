"""Serve the built site for editing: no caching, and a page reloads when a build finishes.

`python -m http.server` lets the browser cache, so an edit that has already been rebuilt
still shows the old page until a hard refresh. This sends no-store on everything and
injects a small poller into each HTML response. The injection happens in the response
only, so nothing is written into the output tree and the deployed site never carries it.
"""
import argparse
import http.server
import os
from pathlib import Path

RELOAD = """<script>
(function () {
  var seen = null;
  setInterval(function () {
    fetch("/__built", { cache: "no-store" }).then(function (r) { return r.text(); })
      .then(function (t) {
        if (seen === null) { seen = t; return; }
        if (t !== seen) location.reload();
      }).catch(function () {});
  }, 1000);
})();
</script>"""


class Handler(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header("Cache-Control", "no-store, must-revalidate")
        super().end_headers()

    def do_GET(self):
        if self.path.split("?")[0] == "/__built":
            stamp = Path(self.directory) / ".build-stamp"
            body = (str(stamp.stat().st_mtime_ns) if stamp.exists() else "0").encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        page = self.html_target()
        if page is None:
            return super().do_GET()
        body = page.read_bytes()
        if b"</body>" in body:
            body = body.replace(b"</body>", RELOAD.encode() + b"</body>", 1)
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def html_target(self):
        """The HTML file this request resolves to, or None when it is not one."""
        p = Path(self.translate_path(self.path.split("?")[0]))
        if p.is_dir():
            p = p / "index.html"
        return p if p.is_file() and p.suffix == ".html" else None

    def log_message(self, fmt, *args):
        # log_error passes an HTTPStatus here, so coerce before the substring test.
        if "__built" not in (str(args[0]) if args else ""):
            super().log_message(fmt, *args)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--directory", required=True)
    ap.add_argument("--port", type=int, default=8000)
    a = ap.parse_args()
    os.chdir(a.directory)
    http.server.ThreadingHTTPServer.allow_reuse_address = True
    srv = http.server.ThreadingHTTPServer(
        ("", a.port),
        lambda *x: Handler(*x, directory=a.directory))
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
