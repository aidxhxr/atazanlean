import functools, http.server, json, re, subprocess, tempfile, threading
from pathlib import Path

from PIL import Image

ROOT = Path(__file__).absolute().parent.parent
DIST = ROOT / "site" / "dist"
DOCS = ROOT / "docs"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
TMP = Path(tempfile.mkdtemp())


def serve():
    class Quiet(http.server.SimpleHTTPRequestHandler):
        def log_message(self, *a):
            pass

    handler = functools.partial(Quiet, directory=str(DIST))
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return f"http://127.0.0.1:{srv.server_address[1]}/"


def shot(url, w, h, scale):
    out = TMP / "shot.png"
    subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--hide-scrollbars", "--no-first-run", f"--user-data-dir={TMP / 'profile'}",
                    f"--window-size={w},{h}", f"--force-device-scale-factor={scale}", "--virtual-time-budget=6000", f"--screenshot={out}", url],
                   check=True, capture_output=True)
    return Image.open(out).convert("RGB")


def tokens(theme):
    css = (ROOT / "site" / "style.css").read_text()
    block = css.split(":root[data-theme=light]")[1 if theme == "light" else 0]
    block = block[:block.index("}")]
    return {k: tuple(int(v[i:i + 2], 16) for i in (0, 2, 4)) for k, v in re.findall(r"--(\w+): #([0-9a-f]{6})", block)}


def palette(theme):
    t = tokens(theme)
    mix = lambda a, b, s: tuple(round(x + (y - x) * s) for x, y in zip(a, b))
    cols = [t["bg"]] + [mix(t["bg"], t[f"k{i}"], s) for i in range(8) for s in (.25, .5, .75, 1)]
    cols += [mix(t["bg"], t["ink"], i / 16) for i in range(1, 17)] + [t[k] for k in ("mute", "faint", "hair", "line")]
    cols = list(dict.fromkeys(cols))
    pal = Image.new("P", (1, 1))
    pal.putpalette([v for c in cols for v in c] + list(cols[0]) * (256 - len(cols)))
    return pal


def main():
    base = serve()
    days = [f["day"] for f in json.loads((DIST / "d" / "cloth.json").read_text())["frames"]]
    for theme in ("dark", "light"):
        pal = palette(theme)
        frames = [shot(f"{base}?theme={theme}&day={d}", 1280, 860, 1.5).crop((0, 0, 1920, 1190)).resize((1440, 892), Image.LANCZOS)
                  .quantize(palette=pal, dither=Image.NONE) for d in days]
        frames[0].save(DOCS / f"hero-{theme}.gif", save_all=True, append_images=frames[1:], duration=[1500] * (len(days) - 1) + [3500], loop=0, optimize=True)
        for name, route in (("article", "article-k95-42"), ("write", "write")):
            shot(f"{base}?theme={theme}#{route}", 1280, 800, 1.5).resize((1440, 900), Image.LANCZOS).quantize(colors=256, dither=Image.NONE) \
                .save(DOCS / f"site-{name}-{theme}.png", optimize=True)
    shot(f"{base}?card", 1200, 630, 1).save(ROOT / "site" / "card.png", optimize=True)
    for f in sorted(list(DOCS.glob("hero-*")) + list(DOCS.glob("site-*")) + [ROOT / "site" / "card.png"]):
        print(f"{f.stat().st_size:>9,}  {f.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
