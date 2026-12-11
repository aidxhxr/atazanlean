import datetime, json, re, shutil, sys
from pathlib import Path

SITE = Path(__file__).absolute().parent
ROOT = SITE.parent
DATA = ROOT / "data"
DIST = Path(sys.argv[1]).absolute() if __name__ == "__main__" and len(sys.argv) > 1 else SITE / "dist"
URL = "https://atazan.aidxhxr.com/"
SOURCE = "https://github.com/aidxhxr/atazanlean"
ORDER = ["1995", "1998", "2007", "2011", "2017", "2019", "2022a", "2022b", "2026"]
RANK = {a: i for i, a in enumerate(ORDER)}
WORD = re.compile(r"\w+")
LANG = {"rus": "ru", "kaz": "kk", "eng": "en"}
START = 20260701


def load(name):
    p = DATA / name
    return json.loads(p.read_text()) if p.exists() else None


def chars(text, pos):
    return len(text.encode()[:pos].decode())


def status(e):
    c = e.get("check")
    if not c:
        return "none"
    if c[0]["kind"] == "reference":
        return "ref"
    return "own" if c[0]["act"] == e["act"] else "other"


def words(s):
    return len(WORD.findall(s or ""))


def fnv(s):
    x = 0x811C9DC5
    b = s.encode("utf-16-le")
    for i in range(0, len(b), 2):
        x = ((x ^ (b[i] | b[i + 1] << 8)) * 0x01000193) & 0xFFFFFFFF
    return x


def splice_runs(runs, p, old, new, act):
    out, i, end, done = [], 0, p + len(old), False
    for t, a in runs:
        s, e = i, i + len(t)
        i = e
        if e <= p and not (s == e == p):
            out.append([t, a])
            continue
        if not done and s >= p:
            if new:
                out.append([new, act])
            done = True
        if s >= end:
            out.append([t, a])
            continue
        if s < p:
            out.append([t[:p - s], a])
            if new:
                out.append([new, act])
            done = True
        if e > end:
            out.append([t[end - s:], a])
    if not done and new:
        out.append([new, act])
    return [r for r in out if r[0]]


def authors(runs):
    txt = "".join(t for t, _ in runs)
    own = []
    for t, a in runs:
        own += [RANK[a]] * len(t)
    return rle(max(own[m.start():m.end()]) for m in WORD.finditer(txt))


def replay(arts, days, picture):
    reader, hist, pic, last = [], [], {d: [] for d in days}, {}
    for art in arts:
        t = art["first"]
        runs = [[t, "1995"]] if t is not None and picture else None
        out = []
        di = 0
        for e in art["edits"] + [None]:
            while di < len(days) and (e is None or e["day"] > days[di]):
                if picture and runs:
                    pic[days[di]].append([art["id"], art["section"], authors(runs)])
                di += 1
            if e is None:
                break
            st = status(e)
            r = {"d": e["day"], "a": e["act"], "s": st}
            if e.get("typo"):
                r["t"] = 1
            if e.get("check") and st == "other":
                r["ca"] = e["check"][0]["act"]
            if st == "ref":
                r["q"] = e["check"][0]["quote"]
            h = {"id": art["id"], **r}
            if e["op"] == "create":
                r["op"], r["n"] = "c", e["new"]
                h["op"], h["add"] = "c", words(e["new"])
                t, runs = e["new"], ([[e["new"], e["act"]]] if picture else None)
            elif e["op"] == "omit":
                r["op"] = h["op"] = "x"
                h["rem"] = words(t)
                t, runs = None, None
            else:
                p = chars(t, e["pos"])
                assert t[p:p + len(e["old"])] == e["old"], (art["id"], e)
                r["p"], r["o"], r["n"] = p, e["old"], e["new"]
                h["add"], h["rem"] = words(e["new"]), words(e["old"])
                if picture:
                    runs = splice_runs(runs, p, e["old"], e["new"], e["act"])
                t = t[:p] + e["new"] + t[p + len(e["old"]):]
                if runs is not None:
                    assert "".join(x for x, _ in runs) == t
            out.append(r)
            hist.append(h)
        assert t == art["last"], art["id"]
        if runs:
            last[art["id"]] = runs
        reader.append({"id": art["id"], "sec": art["section"], "f": art["first"], "e": out, "h": fnv(t) if t is not None else None})
    return reader, hist, pic, last


def rle(xs):
    out = []
    for x in xs:
        if out and out[-2] == x:
            out[-1] += 1
        else:
            out += [x, 1]
    return out


def carried(k26, kept, last):
    own, text = {}, {}
    for i, runs in last.items():
        own[i] = [RANK[a] for t, a in runs for _ in t]
        text[i] = "".join(t for t, _ in runs)
    out = []
    for art in k26:
        t = art["first"]
        who, src = [RANK["2026"]] * len(t), [""] * len(t)
        for r in (kept.get(art["id"]) or {}).get("runs", []):
            f = str(r["from"])
            assert t[r["start"]:r["end"]] == text[f][r["fromStart"]:r["fromEnd"]], (art["id"], r)
            for k in range(r["end"] - r["start"]):
                who[r["start"] + k], src[r["start"] + k] = own[f][r["fromStart"] + k], f
        ms = list(WORD.finditer(t))
        out.append([art["id"], art["section"], rle(max(who[m.start():m.end()]) for m in ms), rle(src[m.start()] for m in ms)])
    return out


def eng_texts(ngr):
    out, sections = {}, []
    for f in sorted((DATA / "text").glob(f"{ngr}.eng.*.json")):
        d = json.loads(f.read_text())
        day = datetime.date.fromisoformat(d["day"]) + datetime.timedelta(days=1)
        day = int(day.strftime("%Y%m%d"))
        if ngr.startswith("K26"):
            day = START
        for a in d["articles"]:
            prev = out.setdefault(a["id"], [])
            if not prev or prev[-1][1] != a["text"]:
                prev.append([day, a["text"]])
        sections = d["sections"]
    return out, sections


def norm_doc(x):
    return "k26" if "26" in str(x or "").lower() else "k95"


def norm_lang(x):
    x = str(x or "ru").lower()
    return "kk" if x.startswith("k") else "en" if x.startswith("e") else "ru"


def norm_day(x):
    s = re.sub(r"\D", "", str(x or ""))
    return int(s[:8]) if len(s) >= 8 else None


def items(x):
    if isinstance(x, list):
        return x
    if isinstance(x, dict):
        for k in ("tests", "items", "rules", "list"):
            if isinstance(x.get(k), list):
                return x[k]
    return []


def powers_out(p):
    if not isinstance(p, dict) or not isinstance(p.get("counts"), dict):
        return None
    days = [int(d) for d in p["days"]]
    kinds = p.get("kinds") or sorted({k for h in p["counts"].values() for d in h.values() for k in d})
    holders = [{"h": h, "c": {k: [p["counts"][h].get(str(d), {}).get(k, 0) for d in days] for k in kinds}}
               for h in (p.get("holders") or list(p["counts"]))]
    rules = [{"h": r.get("holder"), "k": r.get("kind"), "m": r.get("modality"), "doc": norm_doc(r.get("constitution")),
              "a": str(r.get("article", "")), "t": r.get("action"), "q": r.get("quote"),
              "d": sum(1 << days.index(int(d)) for d in r.get("days", []) if int(d) in days)} for r in p.get("rules", [])]
    return {"days": days, "kinds": kinds, "holders": holders, "rules": rules}


def toc(arts):
    out = []
    for a in arts:
        if not out or out[-1][0] != a["section"]:
            out.append([a["section"], []])
        out[-1][1].append(a["id"])
    return out


def theorems():
    out = []
    for f in sorted((ROOT / "AtaZan").rglob("*.lean")):
        lines, ns = f.read_text().split("\n"), []
        for i, l in enumerate(lines):
            m = re.match(r"(namespace|end)\s+(\S+)\s*$", l)
            if m and m[1] == "namespace":
                ns.append(m[2])
            elif m and ns and ns[-1] == m[2]:
                ns.pop()
            m = re.match(r"(?:@\[[^\]]*\]\s*)?(theorem|cite|citeKk|test|bill)\s+([^\s:({\[]+)", l)
            if not m:
                continue
            if m[1] == "bill":
                out.append({"f": str(f.relative_to(ROOT)), "n": m[2], "q": ".".join(ns + [m[2]]), "k": "bill", "l": i + 1,
                            "d": re.search(r'"(.*?)"', l)[1] + "."})
                continue
            doc, j = "", i - 1
            if j >= 0 and lines[j].rstrip().endswith("-/"):
                k = j
                while k >= 0 and "/--" not in lines[k]:
                    k -= 1
                if k >= 0:
                    doc = " ".join(x.strip() for x in lines[k:j + 1]).removeprefix("/--").removesuffix("-/").strip()
            q = ".".join(ns + [m[2]])
            t = {"f": str(f.relative_to(ROOT)), "n": re.sub(r"^AtaZan\.(?:(?:Model|Compare|Charter)\.)?", "", q), "q": q, "k": "cite" if m[1] == "citeKk" else m[1], "l": i + 1}
            if doc:
                t["d"] = doc
            q = re.search(r'(?:says|law!)\s*"((?:[^"\\]|\\.)*)"', l) if m[1] != "theorem" else None
            if q:
                t["s"] = json.loads('"' + q[1] + '"').strip()
            out.append(t)
    return out


def demo(hist):
    src = (ROOT / "AtaZan" / "K95" / "SI.lean").read_text()
    edit = re.search(r'⟨"2019", (\d+), \.splice (\d+) law!"([^"]*)" law!"([^"]*)"⟩', src)
    thm = re.search(r"^theorem \w+ : .*$", src, re.M)[0]
    seen = re.search(rf'⟨K95\.a2\.ru, {edit[1]}, {edit[2]}, act2019\.ru, (\d+), law!"{edit[4]}"⟩', (ROOT / "AtaZan" / "Passages.lean").read_text())
    line = next(l for l in hist["acts"]["2019"]["rus"].split("\n") if edit[4] in l)
    return {"code": edit[0], "thm": thm, "day": int(edit[1]), "pos": int(edit[2]), "old": edit[3], "new": edit[4], "at": int(seen[1]), "law": line}


def main():
    hist = load("history.json")
    compare = load("compare.json")
    days = sorted({a["since"] for a in hist["k95"]["rus"]} | {e["day"] for a in hist["k95"]["rus"] for e in a["edits"]})
    red = {days[0]: "1995"}
    for a in hist["k95"]["rus"]:
        for e in a["edits"]:
            red[e["day"]] = e["act"]
    out, edits, frames = {}, {}, None
    for lang in ("rus", "kaz"):
        reader, edits[lang], pic, last = replay(hist["k95"][lang], days, True)
        new = carried(hist["k26"][lang], compare["kept"][lang]["articles"], last)
        out[LANG[lang]] = {"k95": reader, "k26": {a["id"]: a["first"] for a in hist["k26"][lang]}}
        out[LANG[lang]]["k26w"] = {a[0]: a[2:] for a in new}
        if lang == "rus":
            frames = [{"day": d, "arts": pic[d]} for d in days] + [{"day": START, "arts": new}]
    en95, sec95en = eng_texts("K950001000_")
    en26, sec26en = eng_texts("K2600000000")
    out["en"] = {"k95": en95, "k26": {i: v[-1][1] for i, v in en26.items()}}
    ids95 = [a["id"] for a in hist["k95"]["rus"]]

    def count(a):
        return sum(a[2][1::2])

    tl = [[d, sum(e.get("add", 0) for e in edits["rus"] if e["d"] == d), sum(e.get("rem", 0) for e in edits["rus"] if e["d"] == d),
           len({e["id"] for e in edits["rus"] if e["d"] == d})] for d in days]
    tl[0][1:] = [sum(count(a) for a in frames[0]["arts"]), 0, len(frames[0]["arts"])]
    fresh = sum(n for a in frames[-1]["arts"] for k, n in zip(a[2][::2], a[2][1::2]) if k == RANK["2026"])
    tl.append([START, fresh, sum(count(a) for a in frames[-2]["arts"]), len(frames[-1]["arts"])])

    acts = []
    for aid, a in hist["acts"].items():
        x = {"id": aid, "ngr": a["ngr"], "name": a["name"], "day": a["day"],
             "days": sorted({e["d"] for lang in edits for e in edits[lang] if e["a"] == aid})}
        for lang in ("rus", "kaz"):
            es = [e for e in edits[lang] if e["a"] == aid]
            by = {}
            for e in es:
                k = "gone" if e.get("op") == "x" else "mark" if e["s"] == "none" and e.get("t") else e["s"]
                by[k] = by.get(k, 0) + 1
            x[LANG[lang]] = {"arts": len({e["id"] for e in es}), "add": sum(e.get("add", 0) for e in es),
                             "rem": sum(e.get("rem", 0) for e in es), "n": len(es), "by": by}
        acts.append(x)
    acts.sort(key=lambda a: RANK[a["id"]])

    charter = items(load("charter.json"))
    findings = items(load("findings.json"))
    for f in findings:
        for q in f.get("quotes", []):
            q["doc"], q["lang"], q["day"] = norm_doc(q.get("constitution")), norm_lang(q.get("lang")), norm_day(q.get("day"))
            q["article"] = str(q.get("article", "")).replace("_", "-").lstrip("a") if q.get("article") is not None else ""
    thms = theorems()
    pw = powers_out(load("powers.json"))
    pfile = ROOT / "AtaZan" / "Passages.lean"
    own = lambda lang: sum(1 for e in edits[lang] if e["s"] == "own")
    kept = {LANG[lang]: {"words": compare["kept"][lang]["words"], "kept": compare["kept"][lang]["kept"],
                         "secs": [[s["section"], s["words"], s["kept"]] for s in compare["kept"][lang]["sections"]]} for lang in ("rus", "kaz")}
    refs, langs = compare["references"], compare["languages"]
    stats = {"arts95": sum(1 for i in ids95 if i != "preamble"), "arts26": sum(1 for a in hist["k26"]["rus"] if a["id"] != "preamble"),
             "redactions": len(days), "edits": len(edits["rus"]), "editsKk": len(edits["kaz"]), "own": own("rus"), "ownKk": own("kaz"),
             "passages": len(re.findall(r"^\s*⟨", pfile.read_text(), re.M)), "tests": len(charter), "rules": len(pw["rules"]),
             "theorems": len(thms), "files": len({t["f"] for t in thms}), "refs": len(refs["all"]), "refChecks": refs["checks"],
             "articleDays": langs["articleDays"], **(load("audit.json") or {})}
    secs = lambda doc, en: {"ru": {s["id"]: s["title"] for s in hist["sections"][f"{doc}.rus"]},
                            "kk": {s["id"]: s["title"] for s in hist["sections"][f"{doc}.kaz"]}, "en": {s["id"]: s["title"] for s in en}}
    boot = {"built": int(datetime.date.today().strftime("%Y%m%d")), "source": SOURCE, "stats": stats, "days": days, "red": red, "acts": acts,
            "tl": tl, "findings": findings, "tests": charter, "kept": kept, "demo": demo(hist),
            "drift": refs["drifted"], "split": langs["mismatches"], "enDays": sorted({d for v in en95.values() for d, _ in v}),
            "toc": {"k95": toc(hist["k95"]["rus"]), "k26": toc(hist["k26"]["rus"])},
            "secs": {"k95": secs("k95", sec95en), "k26": secs("k26", sec26en)}}

    if DIST.exists():
        shutil.rmtree(DIST)
    (DIST / "d").mkdir(parents=True)
    for name, obj in (*out.items(), ("powers", pw), ("theorems", thms)):
        (DIST / "d" / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, separators=(",", ":")))
    blob = json.dumps(boot, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    (DIST / "index.html").write_text((SITE / "index.html").read_text().replace("__BOOT__", blob).replace("__URL__", URL))
    for f in ("app.js", "style.css", "card.png"):
        if (SITE / f).exists():
            shutil.copy(SITE / f, DIST / f)
    for f in sorted(DIST.rglob("*")):
        if f.is_file():
            print(f"{f.stat().st_size:>9,}  {f.relative_to(DIST)}")


if __name__ == "__main__":
    main()
