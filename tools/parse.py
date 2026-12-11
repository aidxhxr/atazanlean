import hashlib, json, re, sys
from pathlib import Path
from bs4 import BeautifulSoup, NavigableString, Tag

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "data" / "raw"
OUT = ROOT / "data" / "text"

NOTE_START = re.compile(r"^(Статья\s+\d+(-\d+)?\s+исключена|\d+(-\d+)?\s*-\s*бап\s+(алып|алынып)|Article\s+\d+(-\d+)?\s+(is\s+)?excluded|Сноска|Примечание|Ескерту|Ескертпе|Footnote|Note|Comment|Түсініктеме|РЦПИ|ИЗПИ|ҚР ДСМ|Редакция|Ред\.)", re.I)
DELETED = re.compile(r"(\d+(-\d+)?[.)])?\s*(\(?\s*(пункт|подпункт|часть|абзац)?\s*(исключен\w*|алып тасталды|алынып тасталды|excluded|deleted)\b.*)?", re.I)
ARTICLE = {
    "rus": re.compile(r"^Статья\s+(\d+(?:-\d+)?)\.?$"),
    "kaz": re.compile(r"^(\d+(?:-\d+)?)\s*-\s*бап\.?$"),
    "eng": re.compile(r"^Article\s+(\d+(?:-\d+)?)\.?$"),
}
SECTION = {
    "rus": re.compile(r"^Раздел\s+([IVXLХ]+)\.?\s*(.*)$"),
    "kaz": re.compile(r"^([IVXLІ]+)\s*[-.]?\s*(?:бөлім|бөлiм|БӨЛІМ|БӨЛIМ)\.?\s*(.*)$"),
    "eng": re.compile(r"^Section\s+([IVXL]+)\.?\s*(.*)$", re.I),
}
CYR = "А-Яа-яЁёӘәҒғҚқҢңӨөҰұҮүҺһІі"
HOMO = [(re.compile(rf"(?<=[{CYR}])i|i(?=[{CYR}])"), "і"), (re.compile(rf"(?<=[{CYR}])I|I(?=[{CYR}])"), "І")]


def is_note(el):
    if not isinstance(el, Tag):
        return False
    if el.name == "font":
        return (el.get("color") or "").lower() in ("#800000", "#ff0000") or bool(NOTE_START.match(el.get_text().strip()))
    if "note" in (el.get("class") or []):
        return bool(NOTE_START.match(el.get_text().strip()))
    return False


def noteish(el):
    return isinstance(el, Tag) and (el.name == "font" or "note" in (el.get("class") or []))


def strip_notes(soup):
    for el in list(soup.find_all(is_note)):
        if el.parent is None:
            continue
        sib = el.next_sibling
        el.decompose()
        while sib is not None:
            nxt = sib.next_sibling
            if isinstance(sib, NavigableString):
                if sib.strip() and not re.fullmatch(r"[\s.,;:)(]*", sib):
                    break
                sib.extract()
            elif sib.name == "a" or noteish(sib):
                sib.decompose()
            else:
                break
            sib = nxt


def paragraphs(html):
    soup = BeautifulSoup(html, "lxml")
    strip_notes(soup)
    for a in soup.find_all("a"):
        if re.match(r"^\s*(см\.|қараңыз|see)", a.get_text(), re.I):
            a.decompose()
    for t in soup.find_all("pre"):
        t.replace_with(re.sub(r"\n {5}", "\n\xa0\xa0\xa0\xa0\xa0", t.get_text()))
    for t in soup.find_all("a"):
        if not t.get_text(strip=True) and (t.get("name") or t.get("id")):
            t.insert_before("\n¶")
    for t in soup.find_all(["br", "p", "h3", "h2", "h1", "div", "tr"]):
        t.insert_before("\n¶")
        t.insert_after("\n¶")
    text = soup.get_text()
    text = text.replace("\xa0" * 5, "\n¶")
    out = []
    for chunk in text.split("¶"):
        s = re.sub(r"\s+", " ", chunk.replace("\xa0", " ")).strip()
        s = s.replace("<*>", "").strip()
        s = re.sub(r"\s+([.,;:!?)»])", r"\1", s)
        s = re.sub(r"([(«])\s+", r"\1", s)
        if DELETED.fullmatch(s):
            continue
        if s:
            out.append(s)
    return out


def canon(s, lang):
    s = re.sub(r"\s*#$", "", s)
    if lang == "kaz":
        s = s.replace("ə", "ә").replace("Ə", "Ә")
        for rx, rep in HOMO:
            s = rx.sub(rep, s)
    return s


def split_articles(paras, lang):
    arts, order, sections = {}, [], []
    cur, sec, pending_sec = "preamble", None, False
    arts[cur] = {"section": None, "paras": []}
    order.append(cur)
    for p in paras:
        if NOTE_START.match(p):
            continue
        m = ARTICLE[lang].match(p)
        if m:
            cur = m.group(1)
            if cur in arts:
                cur = cur + "'"
            arts[cur] = {"section": sec, "paras": []}
            order.append(cur)
            pending_sec = False
            continue
        m = SECTION[lang].match(p)
        if m and len(p) < 120:
            sec = m.group(1).replace("Х", "X").replace("І", "I")
            sections.append({"id": sec, "title": m.group(2).strip()})
            pending_sec = True
            continue
        if pending_sec:
            sections[-1]["title"] = (sections[-1]["title"] + " " + p).strip()
            continue
        arts[cur]["paras"].append(p)
    if arts["preamble"]["paras"]:
        arts["preamble"]["paras"] = [" ".join(arts["preamble"]["paras"])]
    return [{"id": k, "section": arts[k]["section"], "text": "\n".join(arts[k]["paras"]) + "\n"} for k in order if arts[k]["paras"]], sections


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    seen = {}
    for f in sorted(RAW.glob("K*.*.*.*.json")):
        ngr, lang, day, _ = f.name.split(".")[:4]
        d = json.loads(f.read_text())
        d = d.get("document", d)
        html = d["text_content"]
        h = hashlib.sha256(html.encode()).hexdigest()
        key = (ngr, lang, day)
        if seen.get(key) == h:
            continue
        seen[key] = h
        paras = [canon(p, lang) for p in paragraphs(html)]
        arts, sections = split_articles(paras, lang)
        name = f"{ngr}.{lang}.{day}.json"
        (OUT / name).write_text(json.dumps({"ngr": ngr, "lang": lang, "day": day, "source": f.name, "sections": sections, "articles": arts}, ensure_ascii=False, indent=1))
        print(name, len(arts), "articles", sum(len(a["text"]) for a in arts), "chars")


if __name__ == "__main__":
    main()
