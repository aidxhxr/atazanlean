import json, sys
from pathlib import Path

import matplotlib
matplotlib.use("svg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).absolute().parent.parent
sys.path.insert(0, str(ROOT / "site"))
import build as site

OUT = ROOT / "docs"
DATA = ROOT / "data"

THEMES = {
    "light": {"bg": "#ffffff", "text": "#1f2328", "muted": "#59636e", "grid": "#d8dee4",
              "acts": ["#23252c", "#2f66bf", "#0e8a6c", "#9aa0a8", "#c98a00", "#9aa0a8", "#8a47f2", "#dc78af"],
              "one": "#2f66bf", "two": "#c98a00"},
    "dark": {"bg": "#0d1117", "text": "#e6edf3", "muted": "#9198a1", "grid": "#30363d",
             "acts": ["#dcdad3", "#47a0ee", "#1fa88a", "#7b808a", "#cc921b", "#7b808a", "#8f66e5", "#aa3d8c"],
             "one": "#47a0ee", "two": "#cc921b"},
}
ACTS = ["1995", "1998", "2007", "2011", "2017", "2019", "2022a", "2022b"]
NAMES = {"1995": "1995 original", "1998": "1998 law", "2007": "2007 law", "2011": "2011 law", "2017": "2017 law",
         "2019": "2019 law", "2022a": "June 2022 referendum", "2022b": "September 2022 law"}
MONTHS = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()


def day(d):
    return f"{d % 100} {MONTHS[d // 100 % 100 - 1]}\n{d // 10000}"


def figure(t, w, h):
    plt.rcParams.update({"font.family": "Arial", "font.size": 10.5, "svg.fonttype": "none",
                         "text.color": t["text"], "axes.labelcolor": t["muted"],
                         "xtick.color": t["muted"], "ytick.color": t["muted"]})
    fig, ax = plt.subplots(figsize=(w, h), dpi=100)
    fig.patch.set_facecolor(t["bg"])
    ax.set_facecolor(t["bg"])
    for s in ax.spines.values():
        s.set_visible(False)
    ax.tick_params(length=0)
    return fig, ax


def title(fig, t, head, sub):
    fig.text(0.02, 0.95, head, fontsize=14, fontweight="bold", color=t["text"], va="top")
    fig.text(0.02, 0.875, sub, fontsize=10.5, color=t["muted"], va="top")


def save(fig, name, theme):
    OUT.mkdir(exist_ok=True)
    fig.savefig(OUT / f"{name}-{theme}.svg", facecolor=fig.get_facecolor())
    plt.close(fig)


def replayed():
    hist = site.load("history.json")
    days = sorted({a["since"] for a in hist["k95"]["rus"]} | {e["day"] for a in hist["k95"]["rus"] for e in a["edits"]})
    _, edits, pic, _ = site.replay(hist["k95"]["rus"], days, True)
    return days, edits, pic


def words(days, pic, theme):
    t = THEMES[theme]
    counts = []
    for d in days:
        c = [0] * len(ACTS)
        for _, _, rle, *_ in pic[d]:
            for r, n in zip(rle[::2], rle[1::2]):
                c[r] += n
        counts.append(c)
    fig, ax = figure(t, 9.2, 4.6)
    fig.subplots_adjust(left=0.08, right=0.74, top=0.74, bottom=0.15)
    x = range(len(days))
    base = [0] * len(days)
    for i, a in enumerate(ACTS):
        h = [c[i] for c in counts]
        ax.bar(x, h, bottom=base, width=0.62, color=t["acts"][i], edgecolor=t["bg"], linewidth=1.2)
        base = [b + v for b, v in zip(base, h)]
    for xi, total in zip(x, base):
        ax.text(xi, total + 120, f"{total:,}", ha="center", va="bottom", fontsize=9, color=t["muted"])
    ax.set_xticks(list(x), [day(d) for d in days], fontsize=9)
    ax.set_ylim(0, max(base) * 1.1)
    ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f"{int(v):,}"))
    ax.grid(axis="y", color=t["grid"], linewidth=0.8)
    ax.set_axisbelow(True)
    last = counts[-1]
    for i, a in reversed(list(enumerate(ACTS))):
        y = 0.86 - (len(ACTS) - 1 - i) * 0.085
        fig.patches.append(matplotlib.patches.FancyBboxPatch((0.765, y + 0.004), 0.014, 0.028, boxstyle="round,pad=0,rounding_size=0.003",
                                                             transform=fig.transFigure, color=t["acts"][i], figure=fig))
        fig.text(0.788, y + 0.018, NAMES[a], fontsize=10, color=t["text"], va="center")
        fig.text(0.985, y + 0.018, f"{last[i]:,}", fontsize=10, color=t["muted"], va="center", ha="right")
    fig.text(0.765, 0.86 + 0.085, "Words on 1 Jan 2023", fontsize=9, color=t["muted"], va="center")
    title(fig, t, "Who wrote the words of the 1995 Constitution",
          "Russian text on each of its nine redaction days. Each word is credited to the act that last wrote it.")
    save(fig, "words", theme)


def edits(edits, theme):
    t = THEMES[theme]
    add = {a: 0 for a in ACTS[1:]}
    rem = {a: 0 for a in ACTS[1:]}
    n = {a: 0 for a in ACTS[1:]}
    for e in edits:
        add[e["a"]] += e.get("add", 0)
        rem[e["a"]] += e.get("rem", 0)
        n[e["a"]] += 1
    acts = ACTS[1:]
    fig, ax = figure(t, 9.2, 4.2)
    fig.subplots_adjust(left=0.29, right=0.97, top=0.72, bottom=0.08)
    y = list(range(len(acts)))[::-1]
    ax.barh(y, [add[a] for a in acts], height=0.6, color=t["one"], edgecolor=t["bg"], linewidth=1)
    ax.barh(y, [-rem[a] for a in acts], height=0.6, color=t["two"], edgecolor=t["bg"], linewidth=1)
    m = max(max(add.values()), max(rem.values()))
    for yi, a in zip(y, acts):
        ax.text(add[a] + m * 0.015, yi, f"+{add[a]:,}", va="center", fontsize=9, color=t["text"])
        ax.text(-rem[a] - m * 0.015, yi, f"−{rem[a]:,}", va="center", ha="right", fontsize=9, color=t["text"])
    ax.set_yticks(y, [f"{NAMES[a]}  ·  {n[a]} edits" for a in acts], fontsize=10, color=t["text"])
    ax.set_xlim(-m * 1.25, m * 1.25)
    ax.set_xticks([])
    ax.axvline(0, color=t["grid"], linewidth=1)
    fig.text(0.29 + 0.68 * 0.25, 0.75, "words removed", ha="center", fontsize=9.5, color=t["muted"])
    fig.text(0.29 + 0.68 * 0.75, 0.75, "words inserted", ha="center", fontsize=9.5, color=t["muted"])
    title(fig, t, "What each amendment did to the 1995 Constitution",
          "Russian text. Edits come from comparing redactions word by word; Lean replays all 445 of them.")
    save(fig, "edits", theme)


def powers(theme):
    t = THEMES[theme]
    p = json.loads((DATA / "powers.json").read_text())
    days = [d for d in p["days"] if d < site_k26()]
    v = [p["counts"]["President"][str(d)]["power"] for d in days]
    fig, ax = figure(t, 9.2, 3.8)
    fig.subplots_adjust(left=0.08, right=0.95, top=0.7, bottom=0.17)
    x = list(range(len(days)))
    ax.step(x + [x[-1] + 0.6], v + [v[-1]], where="post", color=t["one"], linewidth=2)
    ax.scatter(x, v, s=36, color=t["one"], edgecolor=t["bg"], linewidth=1.5, zorder=3)
    for xi, vi, prev in zip(x, v, [None] + v[:-1]):
        if vi != prev:
            ax.text(xi + 0.04, vi + 1.2, str(vi), fontsize=9.5, color=t["text"])
    ax.set_xticks(x, [day(d) for d in days], fontsize=9)
    ax.set_ylim(90, 120)
    ax.set_xlim(-0.3, x[-1] + 0.7)
    ax.grid(axis="y", color=t["grid"], linewidth=0.8)
    ax.set_axisbelow(True)
    title(fig, t, "Powers of the President under the 1995 Constitution",
          "Rules read from the whole text and counted on each redaction day. Every rule's quote is checked in Lean.")
    save(fig, "powers", theme)


def site_k26():
    return 20260701


def kept(theme):
    t = THEMES[theme]
    c = json.loads((DATA / "compare.json").read_text())["kept"]
    _, secs = site.eng_texts("K2600000000")
    names = {"preamble": "Preamble"} | {s["id"]: f"{s['id']}. {s['title']}" for s in secs}
    names["VIII"] = "VIII. Justice, Prosecutor’s Office"
    names["IX"] = "IX. Local government"
    names["X"] = "X. Amendments"
    names["XI"] = "XI. Final and transitional"
    names["II"] = "II. Rights, freedoms, duties"
    names["I"] = "I. Constitutional system"
    ru = {s["section"]: s for s in c["rus"]["sections"]}
    kk = {s["section"]: s for s in c["kaz"]["sections"]}
    order = [s["section"] for s in c["rus"]["sections"]]
    fig, ax = figure(t, 9.2, 6.4)
    fig.subplots_adjust(left=0.3, right=0.93, top=0.74, bottom=0.04)
    y = [len(order) - 1 - i for i in range(len(order))]
    h = 0.36
    ax.barh([v + h / 2 + 0.02 for v in y], [ru[s]["share"] * 100 for s in order], height=h, color=t["one"])
    ax.barh([v - h / 2 - 0.02 for v in y], [kk[s]["share"] * 100 for s in order], height=h, color=t["two"])
    for v, s in zip(y, order):
        ax.text(ru[s]["share"] * 100 + 1, v + h / 2 + 0.02, f"{ru[s]['share'] * 100:.0f}%", va="center", fontsize=8.5, color=t["text"])
        ax.text(kk[s]["share"] * 100 + 1, v - h / 2 - 0.02, f"{kk[s]['share'] * 100:.0f}%", va="center", fontsize=8.5, color=t["muted"])
    ax.set_yticks(y, [names.get(s, s) for s in order], fontsize=10, color=t["text"])
    ax.set_xlim(0, 100)
    ax.set_xticks([0, 25, 50, 75, 100], ["0%", "25%", "50%", "75%", "100%"], fontsize=9)
    ax.xaxis.tick_top()
    ax.grid(axis="x", color=t["grid"], linewidth=0.8)
    ax.set_axisbelow(True)
    for i, (lab, col, val) in enumerate([("Russian", t["one"], c["rus"]["share"]), ("Kazakh", t["two"], c["kaz"]["share"])]):
        x0 = 0.02 + i * 0.22
        fig.patches.append(matplotlib.patches.Rectangle((x0, 0.811), 0.012, 0.018, transform=fig.transFigure, color=col, figure=fig))
        fig.text(x0 + 0.02, 0.82, f"{lab}, {val * 100:.1f}% overall", fontsize=10, color=t["text"], va="center")
    title(fig, t, "How much of the 2026 Constitution is the 1995 text",
          "Share of words in runs of five or more found letter for letter in the 1995 text of 30 June 2026, by section.")
    save(fig, "kept", theme)


def main():
    days, ed, pic = replayed()
    for theme in THEMES:
        words(days, pic, theme)
        edits(ed, theme)
        powers(theme)
        kept(theme)
    for f in sorted(OUT.glob("*.svg")):
        print(f.name, f.stat().st_size)


if __name__ == "__main__":
    main()
