import datetime, json, re, shutil
from pathlib import Path

SITE = Path(__file__).absolute().parent
ROOT = SITE.parent
DATA = ROOT / "data"
DIST = SITE / "dist"
ORDER = ["1995", "1998", "2007", "2011", "2017", "2019", "2022a", "2022b", "2026"]
RANK = {a: i for i, a in enumerate(ORDER)}
WORD = re.compile(r"\w+")
LANG = {"rus": "ru", "kaz": "kk", "eng": "en"}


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


def clip(s, n=360):
    return s if len(s) <= n else s[:n].rsplit(" ", 1)[0] + " …"


def context(t, p, q):
    a = t[:p].split("\n")[-1]
    if len(a) > 70:
        a = "…" + a[-70:].split(" ", 1)[-1]
    b = t[q:].split("\n")[0]
    if len(b) > 70:
        b = b[:70].rsplit(" ", 1)[0] + "…"
    return a, b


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
    rle = []
    for m in WORD.finditer(txt):
        c = max(own[m.start():m.end()])
        if rle and rle[-2] == c:
            rle[-1] += 1
        else:
            rle += [c, 1]
    return rle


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
            h = {"id": art["id"], **r}
            if e.get("check") and st == "other":
                h["ca"] = e["check"][0]["act"]
            if st == "ref":
                h["q"] = e["check"][0]["quote"]
            if e["op"] == "create":
                r["op"], r["n"] = "c", e["new"]
                h["op"], h["n"], h["add"] = "c", clip(e["new"]), words(e["new"])
                t, runs = e["new"], ([[e["new"], e["act"]]] if picture else None)
            elif e["op"] == "omit":
                r["op"] = h["op"] = "x"
                h["rem"] = words(t)
                t, runs = None, None
            else:
                p = chars(t, e["pos"])
                assert t[p:p + len(e["old"])] == e["old"], (art["id"], e)
                r["p"], r["o"], r["n"] = p, e["old"], e["new"]
                h["o"], h["n"] = clip(e["old"], 240), clip(e["new"], 240)
                h["cb"], h["cn"] = context(t, p, p + len(e["old"]))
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
        reader.append({"id": art["id"], "sec": art["section"], "f": art["first"], "e": out})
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
    own = {}
    for i, runs in last.items():
        own[i] = [RANK[a] for t, a in runs for _ in t]
        last[i] = "".join(t for t, _ in runs)
    out = []
    for art in k26:
        t = art["first"]
        who, src = [RANK["2026"]] * len(t), [""] * len(t)
        for r in (kept.get(art["id"]) or {}).get("runs", []):
            f = str(r["from"])
            assert t[r["start"]:r["end"]] == last[f][r["fromStart"]:r["fromEnd"]], (art["id"], r)
            for k in range(r["end"] - r["start"]):
                who[r["start"] + k], src[r["start"] + k] = own[f][r["fromStart"] + k], f
        ms = list(WORD.finditer(t))
        out.append([art["id"], art["section"], rle([max(who[m.start():m.end()]) for m in ms]),
                    rle([src[m.start()] for m in ms])])
    return out


def eng_texts(ngr):
    out = {}
    for f in sorted((DATA / "text").glob(f"{ngr}.eng.*.json")):
        d = json.loads(f.read_text())
        day = datetime.date.fromisoformat(d["day"]) + datetime.timedelta(days=1)
        day = int(day.strftime("%Y%m%d"))
        if ngr.startswith("K26"):
            day = 20260701
        for a in d["articles"]:
            prev = out.setdefault(a["id"], [])
            if not prev or prev[-1][1] != a["text"]:
                prev.append([day, a["text"]])
        sections = d["sections"]
    return out, (sections if out else [])


def norm_doc(x):
    x = str(x or "").lower()
    return "k26" if "26" in x else "k95"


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


def shingles(k26, k95):
    grams = {}
    for a in k95:
        w = [m.group().lower() for m in WORD.finditer(a["last"] or "")]
        for i in range(len(w) - 4):
            grams.setdefault(tuple(w[i:i + 5]), a["id"])
    out = {}
    for a in k26:
        t = a["first"]
        ms = list(WORD.finditer(t))
        w = [m.group().lower() for m in ms]
        src = [None] * len(w)
        for i in range(len(w) - 4):
            f = grams.get(tuple(w[i:i + 5]))
            for j in range(i, i + 5) if f else ():
                src[j] = src[j] or f
        spans = []
        for m, f in zip(ms, src):
            if f and spans and spans[-1][2] == f and not WORD.search(t[spans[-1][1]:m.start()]):
                spans[-1][1] = m.end()
            elif f:
                spans.append([m.start(), m.end(), f])
        out[a["id"]] = spans
    return out


def compare_out(c, hist):
    kept = (c or {}).get("kept") or {}
    out = {"summary": kept.get("summary"), "method": "compare" if kept else "shingles"}
    for lang in ("rus", "kaz"):
        arts = (kept.get(lang) or {}).get("articles")
        if isinstance(arts, dict):
            out[LANG[lang]] = {k: [[r["start"], r["end"], str(r.get("from", ""))] for r in v.get("runs", [])] for k, v in arts.items()}
            if all(isinstance(v.get("words"), int) and isinstance(v.get("kept"), int) for v in arts.values()):
                out.setdefault("n", {})[LANG[lang]] = {k: [v["words"], v["kept"]] for k, v in arts.items()}
        else:
            out[LANG[lang]] = shingles(hist["k26"][lang], hist["k95"][lang])
    langs, refs = (c or {}).get("languages") or {}, (c or {}).get("references") or {}
    if langs:
        out["langs"] = {"summary": langs.get("summary"), "items": langs.get("mismatches", [])}
    if refs:
        out["refs"] = {"summary": refs.get("summary"), "items": refs.get("broken", []) + refs.get("drifted", [])}
    return out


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
    return {"days": days, "kinds": kinds, "holders": holders, "rules": rules, "summary": p.get("summary")}


def toc(arts, sections):
    out = []
    for a in arts:
        if not out or out[-1][0] != a["section"]:
            title = next((x["title"] for x in sections if x["id"] == a["section"]), "Preamble")
            out.append([a["section"], title, []])
        out[-1][2].append(a["id"])
    return out


def main():
    hist = load("history.json")
    days = sorted({a["since"] for a in hist["k95"]["rus"]} | {e["day"] for a in hist["k95"]["rus"] for e in a["edits"]})
    red = {days[0]: "1995"}
    for a in hist["k95"]["rus"]:
        for e in a["edits"]:
            red[e["day"]] = e["act"]
    k95, k26, acts = {}, {}, {}
    pic = None
    edits = {}
    for lang in ("rus", "kaz"):
        r, h, p, fin = replay(hist["k95"][lang], days, lang == "rus")
        k95[LANG[lang]] = r
        edits[lang] = h
        if lang == "rus":
            pic, last = p, fin
        k26[LANG[lang]] = {a["id"]: a["first"] for a in hist["k26"][lang]}
    en95, sec95en = eng_texts("K950001000_")
    en26, sec26en = eng_texts("K2600000000")
    ids95 = [a["id"] for a in hist["k95"]["rus"]]
    secs95 = {a["id"]: a["section"] for a in hist["k95"]["rus"]}
    kk95 = {a["id"]: a for a in k95["kk"]}
    ru95 = {a["id"]: a for a in k95["ru"]}
    k95out = {"sections": {"ru": hist["sections"]["k95.rus"], "kk": hist["sections"]["k95.kaz"], "en": sec95en},
              "arts": [{"id": i, "sec": secs95[i], "ru": {"f": ru95[i]["f"], "e": ru95[i]["e"]},
                        "kk": {"f": kk95[i]["f"], "e": kk95[i]["e"]} if i in kk95 else None, "en": en95.get(i, [])} for i in ids95]}
    k26out = {"sections": {"ru": hist["sections"]["k26.rus"], "kk": hist["sections"]["k26.kaz"], "en": sec26en},
              "arts": [{"id": a["id"], "sec": a["section"], "ru": a["first"], "kk": k26["kk"].get(a["id"]),
                        "en": (en26.get(a["id"]) or [[0, None]])[-1][1]} for a in hist["k26"]["rus"]]}

    actlist = []
    for aid, a in hist["acts"].items():
        x = {"id": aid, "ngr": a["ngr"], "name": a["name"], "day": a["day"],
             "days": sorted({e["d"] for e in edits["rus"] if e["a"] == aid} | {e["d"] for e in edits["kaz"] if e["a"] == aid})}
        for lang in ("rus", "kaz"):
            es = [e for e in edits[lang] if e["a"] == aid]
            x[LANG[lang]] = {"edits": es, "arts": sorted({e["id"] for e in es}, key=ids95.index),
                             "add": sum(e.get("add", 0) for e in es), "rem": sum(e.get("rem", 0) for e in es)}
        actlist.append(x)
    actlist.sort(key=lambda a: RANK[a["id"]])

    def share(lang):
        es = edits[lang]
        return sum(1 for e in es if e["s"] == "own"), len(es)

    own_ru, n_ru = share("rus")
    own_kk, n_kk = share("kaz")
    pfile = ROOT / "AtaZan" / "Passages.lean"
    passages = len(re.findall(r"^\s*⟨", pfile.read_text(), re.M)) if pfile.exists() else None
    charter = items(load("charter.json"))
    findings = items(load("findings.json"))
    for f in findings:
        for q in f.get("quotes", []):
            q["doc"], q["lang"], q["day"] = norm_doc(q.get("constitution")), norm_lang(q.get("lang")), norm_day(q.get("day"))
            q["article"] = str(q.get("article", "")).replace("_", "-").lstrip("a") if q.get("article") is not None else ""
    compare = load("compare.json")
    cmp = compare_out(compare, hist)
    pw = powers_out(load("powers.json"))

    frames = [{"day": d, "arts": pic[d]} for d in days]
    tl = [[d, sum(e.get("add", 0) for e in edits["rus"] if e["d"] == d), sum(e.get("rem", 0) for e in edits["rus"] if e["d"] == d),
           len({e["id"] for e in edits["rus"] if e["d"] == d})] for d in days]
    tl[0][1:] = [sum(n for a in pic[days[0]] for n in a[2][1::2]), 0, len(pic[days[0]])]
    if compare:
        new = carried(hist["k26"]["rus"], compare["kept"]["rus"]["articles"], last)
        frames.append({"day": 20260701, "arts": new})
        fresh = sum(n for a in new for k, n in zip(a[2][::2], a[2][1::2]) if k == RANK["2026"])
        tl.append([20260701, fresh, sum(n for a in pic[days[-1]] for n in a[2][1::2]), len(new)])
    cloth = {"frames": frames, "k95": [{"id": a["id"], "f": a["f"], "e": a["e"]} for a in k95["ru"]], "k26": k26["ru"]}

    stats = {"arts95": sum(1 for i in ids95 if i != "preamble"), "arts26": sum(1 for a in hist["k26"]["rus"] if a["id"] != "preamble"),
             "redactions": len(days), "edits": n_ru, "editsKk": n_kk, "own": own_ru, "ownKk": own_kk,
             "passages": passages, "tests": len(charter) or None, "findings": len(findings) or None,
             "theorems": sum(len(f.get("lean", [])) for f in findings) or None, "rules": len(pw["rules"]) if pw else None,
             "unexplained": sum(1 for e in edits["rus"] if e["s"] == "none" and e.get("op") != "x"), **(load("audit.json") or {})}
    boot = {"stats": stats, "days": days, "red": red,
            "acts": [{k: a[k] for k in ("id", "ngr", "name", "day", "days")} for a in actlist],
            "tl": tl, "findings": findings,
            "has": {"compare": compare is not None, "powers": pw is not None, "charter": bool(charter)},
            "enDays": sorted({d for v in en95.values() for d, _ in v}),
            "toc": {"k95": toc(hist["k95"]["rus"], sec95en or hist["sections"]["k95.rus"]),
                    "k26": toc(hist["k26"]["rus"], sec26en or hist["sections"]["k26.rus"])}}

    if DIST.exists():
        shutil.rmtree(DIST)
    (DIST / "d").mkdir(parents=True)

    def dump(name, obj):
        (DIST / "d" / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, separators=(",", ":")))

    dump("k95", k95out)
    dump("k26", k26out)
    dump("acts", actlist)
    dump("cloth", cloth)
    dump("compare", cmp)
    if pw:
        dump("powers", pw)
    if charter:
        dump("charter", charter)
    html = (SITE / "index.html").read_text()
    blob = json.dumps(boot, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    (DIST / "index.html").write_text(html.replace("__BOOT__", blob))
    for f in ("app.js", "style.css", "card.png"):
        if (SITE / f).exists():
            shutil.copy(SITE / f, DIST / f)
    for f in sorted(DIST.rglob("*")):
        if f.is_file():
            print(f"{f.stat().st_size:>9,}  {f.relative_to(DIST)}")


if __name__ == "__main__":
    main()
