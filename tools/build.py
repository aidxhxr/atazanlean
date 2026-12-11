import difflib, json, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from parse import paragraphs, canon

ROOT = Path(__file__).resolve().parent.parent
TEXT = ROOT / "data" / "text"
RAW = ROOT / "data" / "raw"

ACTS = {
    "1998": ("Z980000284_", 19981007, "Law of 7 October 1998 No. 284-I"),
    "2007": ("Z070000254_", 20070521, "Law of 21 May 2007 No. 254-III"),
    "2011": ("Z1100000403", 20110202, "Law of 2 February 2011 No. 403-IV"),
    "2017": ("Z1700000051", 20170310, "Law of 10 March 2017 No. 51-VI"),
    "2019": ("Z1900000238", 20190323, "Law of 23 March 2019 No. 238-VI"),
    "2022a": ("Z220000001K", 20220608, "Law of 8 June 2022, adopted at the referendum of 5 June 2022"),
    "2022b": ("Z2200000142", 20220917, "Law of 17 September 2022 No. 142-VII"),
}
REDACTION = {
    "1998-10-06": ("1998", 19981007), "2007-05-20": ("2007", 20070521), "2011-02-01": ("2011", 20110202),
    "2017-03-09": ("2017", 20170310), "2019-03-22": ("2019", 20190323), "2022-06-07": ("2022a", 20220608),
    "2022-09-16": ("2022b", 20220917), "2022-12-31": ("2022a", 20230101),
}
FIRST = {"rus": 19950830, "kaz": 19981007}
K95_END = 20260701
K26_START = 20260701
FOREVER = 99991231


def act_text(ngr, lang):
    d = json.loads((RAW / f"{ngr}.{lang}.json").read_text())
    d = d.get("document", d)
    return "\n".join(canon(p, lang) for p in paragraphs(d["text_content"])) + "\n"


def tokens(s):
    return re.findall(r"\w+|[^\w\s]|\s+", s)


def splices(a, b):
    ta, tb = tokens(a), tokens(b)
    ops = [o for o in difflib.SequenceMatcher(None, ta, tb, autojunk=False).get_opcodes()]
    merged = []
    for op in ops:
        if op[0] == "equal":
            gap = "".join(ta[op[1]:op[2]])
            if merged and merged[-1][0] != "equal" and len(gap) <= 3 and "\n" not in gap:
                merged.append(op)
                continue
        merged.append(op)
    groups, cur = [], None
    for k, op in enumerate(merged):
        if op[0] == "equal":
            gap = "".join(ta[op[1]:op[2]])
            nxt = merged[k + 1] if k + 1 < len(merged) else None
            if cur and nxt and nxt[0] != "equal" and len(gap) <= 3 and "\n" not in gap:
                cur[2], cur[4] = op[2], op[4]
                continue
            if cur:
                groups.append(cur)
                cur = None
            continue
        if cur:
            cur[2], cur[4] = op[2], op[4]
        else:
            cur = [op[0], op[1], op[2], op[3], op[4]]
    if cur:
        groups.append(cur)
    out = []
    for _, i1, i2, j1, j2 in groups:
        pos = len("".join(tb[:j1]).encode())
        out.append({"pos": pos, "old": "".join(ta[i1:i2]), "new": "".join(tb[j1:j2])})
    return out


def apply(t, e):
    b = t.encode()
    old = e["old"].encode()
    assert b[e["pos"]:e["pos"] + len(old)] == old, (e, t[:80])
    return (b[:e["pos"]] + e["new"].encode() + b[e["pos"] + len(old):]).decode()


def fold(s):
    return re.sub(r"[^\w]", "", s).lower()


def locate(kind, passage, texts):
    core = passage.strip()
    if len(core) < 2:
        return None
    for aid, t in texts:
        i = t.find(core)
        if i >= 0:
            return {"act": aid, "pos": len(t[:i].encode()), "quote": core, "kind": kind}
    return None


def paras_around(text, pos, n):
    b = text.encode()
    start = b.rfind(b"\n", 0, pos) + 1
    end = b.find(b"\n", pos + n)
    end = len(b) if end < 0 else end
    return b[start:end].decode()


def lines_found(text, texts):
    parts = [x.strip(" ;,.:\n") for x in text.split("\n")]
    parts = [x for x in parts if len(x) >= 2]
    if not parts:
        return None
    for aid, t in texts:
        found = []
        for x in parts:
            i = t.find(x)
            if i < 0:
                break
            found.append({"act": aid, "pos": len(t[:i].encode()), "quote": x, "kind": "inserted"})
        else:
            return found
    return None


LABEL = re.compile(r"^[\s;.]*(\d+(?:-\d+)?)([.)])")
NUM = r"\d+(?:-\d+)?"
ORD = "первое|второе|третье|четвертое|пятое|первую|вторую|третью|четвертую|пятую|бірінші|екінші|үшінші|төртінші|бесінші"


def blocks(act, art):
    out, cur = [], None
    for line in act.split("\n"):
        if re.match(r"\d+\. ", line):
            head = line.split('"')[0]
            m = re.search(rf"стать(?:е|и|ю|я) ({NUM})", head) or re.search(rf"({NUM})-бап", head)
            cur = [] if m and m[1] == art else None
            if cur is not None:
                out.append(cur)
        if cur is not None:
            cur.append(line)
    return out


def orders(line, n, mark, whole):
    t = line.split('"')[0].strip(" ;.")
    if '"' in line or not re.search(r"исключить$|алып тасталсын$", t):
        return False
    t = re.sub(rf"^{NUM}[.)] ", "", t)
    lst = rf"((?:{NUM}\)?(?:, | и | және )?)+)"
    if not whole:
        return bool(re.search(rf"(?:{ORD}) предложение пункта {n}(?: статьи {NUM})? исключить$|часть (?:{ORD}) пункта {n}(?: статьи {NUM})? исключить$"
                              rf"|{n}-тармақтың (?:{ORD}) (?:сөйлемі|бөлігі) алып тасталсын$", t))
    if mark == ".":
        m = re.search(rf"^(?:[Пп]ункты?) {lst}(?: статьи {NUM})? исключить$", t) or re.search(rf"^(?:{NUM}-баптың )?{lst}-(?:тармақ|тармағы|тармақтар|тармақтары) алып тасталсын$", t)
        return bool(m) and n in re.findall(NUM, m[1])
    m = re.search(rf"^(?:[Пп]одпункты?) {lst}(?: пункта {NUM})?(?: статьи {NUM})? исключить$", t) or re.search(rf"^(?:{NUM}-баптың )?(?:{NUM}-тармағының )?{lst}[ -]?(?:тармақша|тармақшасы|тармақшалар|тармақшалары) алып тасталсын$", t)
    return bool(m) and n in re.findall(NUM, m[1])


def slides(before, pos, old):
    p, n = len(before.encode()[:pos].decode()), len(old)
    q = p
    while q + n < len(before) and before[q] == before[q + n]:
        q += 1
        yield before[q:q + n]
    q = p
    while q > 0 and before[q - 1] == before[q + n - 1]:
        q -= 1
        yield before[q:q + n]


def by_reference(e, before, art, texts):
    m = LABEL.match(e["old"]) or next((x for x in (LABEL.match(o) for o in slides(before, e["pos"], e["old"]) if o.startswith("\n")) if x), None)
    if m:
        n, mark, whole = m[1], m[2], True
    else:
        head = before.encode()[:e["pos"]].decode()
        ns = re.findall(rf"(?:^|\n)({NUM})\. ", head)
        if not ns:
            return None
        n, mark, whole = ns[-1], ".", False
    for aid, t in texts:
        for block in blocks(t, art):
            for line in block:
                if orders(line, n, mark, whole):
                    return [{"act": aid, "kind": "reference", "quote": line.strip(" ;.")}]
    return None


def check(e, before, after, texts, art):
    if e["new"].strip():
        c = locate("inserted", e["new"], texts)
        if c:
            return [c]
        c = lines_found(e["new"], texts)
        if c:
            return c
    c = locate("restated", paras_around(after, e["pos"], len(e["new"].encode())), texts)
    if c:
        return [c]
    if e["old"].strip():
        c = locate("deleted", e["old"], texts) or locate("deleted", e["old"].strip(" ;,.:\n"), texts)
        if c:
            return [c]
        return by_reference(e, before, art, texts)
    return None


def history(lang, acts):
    files = sorted(TEXT.glob(f"K950001000_.{lang}.*.json"))
    versions = []
    for f in files:
        d = json.loads(f.read_text())
        day = d["day"]
        if day == "2026-06-30":
            continue
        versions.append((day, {a["id"]: a for a in d["articles"]}, d["sections"]))
    order = []
    for _, arts, _ in versions:
        for k in arts:
            if k not in order:
                order.append(k)
    last_arts = versions[-1][1]
    order.sort(key=lambda k: (0, 0, 0) if k == "preamble" else (1, int(k.split("-")[0]), int(k.split("-")[1]) if "-" in k else 0))
    out = []
    for k in order:
        first_day, first_arts, _ = versions[0]
        first = first_arts[k]["text"] if k in first_arts else None
        section = next((v[1][k]["section"] for v in reversed(versions) if k in v[1]), None)
        edits, cur = [], first
        for day, arts, _ in versions[1:]:
            aid, eday = REDACTION[day]
            new = arts[k]["text"] if k in arts else None
            if new == cur:
                continue
            if cur is None:
                e = {"act": aid, "day": eday, "op": "create", "new": new}
                oa = [(aid, acts[aid])] + [(x, t) for x, t in acts.items() if x != aid]
                c = locate("inserted", new, oa)
                e["check"] = [c] if c else lines_found(new, oa)
                edits.append(e)
            elif new is None:
                edits.append({"act": aid, "day": eday, "op": "omit", "check": None})
            else:
                t = cur
                order_acts = [(aid, acts[aid])] + [(x, tt) for x, tt in acts.items() if x != aid]
                for s in splices(cur, new):
                    e = {"act": aid, "day": eday, "op": "splice", **s}
                    e["typo"] = fold(s["old"]) == fold(s["new"])
                    e["check"] = check(e, t, new, order_acts, k)
                    edits.append(e)
                    t = apply(t, e)
                assert t == new, k
            cur = new
        out.append({"id": k, "section": section, "since": FIRST[lang], "till": K95_END,
                    "first": first, "edits": edits, "last": cur})
    return out


def k26(lang):
    d = json.loads((TEXT / f"K2600000000.{lang}.2026-03-14.json").read_text())
    return [{"id": a["id"], "section": a["section"], "since": K26_START, "till": FOREVER, "first": a["text"], "edits": [], "last": a["text"]}
            for a in d["articles"]], d["sections"]


def main():
    data = {"acts": {k: {"ngr": v[0], "day": v[1], "name": v[2]} for k, v in ACTS.items()}, "k95": {}, "k26": {}, "sections": {}}
    for lang in ["rus", "kaz"]:
        acts = {k: act_text(v[0], lang) for k, v in ACTS.items()}
        for k, t in acts.items():
            data["acts"][k][lang] = t
        data["k95"][lang] = history(lang, acts)
        data["k26"][lang], data["sections"]["k26." + lang] = k26(lang)
        last = sorted(TEXT.glob(f"K950001000_.{lang}.*.json"))[-1]
        data["sections"]["k95." + lang] = json.loads(last.read_text())["sections"]
    (ROOT / "data" / "history.json").write_text(json.dumps(data, ensure_ascii=False, indent=1))
    for lang in ["rus", "kaz"]:
        es = [e for a in data["k95"][lang] for e in a["edits"]]
        own = sum(1 for e in es if e["check"] and e["check"][0]["act"] == e["act"])
        other = sum(1 for e in es if e["check"] and e["check"][0]["act"] != e["act"])
        none = [e for e in es if not e["check"]]
        typo = [e for e in none if e.get("typo")]
        print(lang, len(data["k95"][lang]), "articles", len(es), "edits;", own, "found in their act,", other, "in another act,", len(none), "not found, of which", len(typo), "only punctuation, spacing or case")


if __name__ == "__main__":
    main()
