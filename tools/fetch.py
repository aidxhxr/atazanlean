import hashlib, json, re, subprocess, time
from pathlib import Path

API = "https://adilet.zan.kz/api"
RAW = Path(__file__).resolve().parent.parent / "data" / "raw"
LANGS = ["rus", "kaz", "eng"]
CONSTITUTIONS = ["K950001000_", "K2600000000"]
RULINGS = ["S2600000089", "S2600000091"]
AMENDMENTS = ["Z980000284_", "Z070000254_", "Z1100000403", "Z1700000051", "Z1900000238", "Z220000001K", "Z2200000142"]


def get(url):
    for i in range(5):
        try:
            return subprocess.run(["curl", "-sSf", "-m", "60", "-A", "atazan-fetch", url], check=True, capture_output=True).stdout
        except Exception:
            if i == 4:
                raise
            time.sleep(2 + 3 * i)


def save(name, url, body, manifest):
    (RAW / name).write_bytes(body)
    manifest[name] = {"url": url, "sha256": hashlib.sha256(body).hexdigest(), "bytes": len(body)}


def doc(ngr, lang, manifest):
    url = f"{API}/documents/by-ngr/{ngr}?language={lang}"
    try:
        body = get(url)
    except Exception as e:
        print("skip", ngr, lang, e)
        return None
    save(f"{ngr}.{lang}.json", url, body, manifest)
    d = json.loads(body)
    return d.get("document", d)


def versions(doc_id, ngr, lang, manifest):
    url = f"{API}/documents/{doc_id}/versions?page=1&page_size=500"
    vs = json.loads(get(url)).get("versions", [])
    out, seen = [], set()
    for v in vs:
        vid = v["document_id"]
        vurl = f"{API}/documents/{vid}?language={lang}"
        body = get(vurl)
        d = json.loads(body)
        d = d.get("document", d)
        if d.get("language") != lang or not d.get("text_content"):
            continue
        key = (v["revision_date"][:10], hashlib.sha256(d["text_content"].encode()).hexdigest())
        if key in seen:
            continue
        seen.add(key)
        name = f"{ngr}.{lang}.{v['revision_date'][:10]}.{vid[:8]}.json"
        save(name, vurl, body, manifest)
        out.append(name)
    return out


def main():
    RAW.mkdir(parents=True, exist_ok=True)
    mpath = RAW.parent / "MANIFEST.json"
    manifest = json.loads(mpath.read_text()) if mpath.exists() else {}
    refs = set()
    for ngr in CONSTITUTIONS:
        for lang in LANGS:
            d = doc(ngr, lang, manifest)
            if d:
                versions(d["id"], ngr, lang, manifest)
                refs |= set(re.findall(r'/docs/([A-Z]\d{9}[0-9A-Z_])', d.get("text_content") or ""))
    for ngr in AMENDMENTS:
        for lang in ["rus", "kaz"]:
            doc(ngr, lang, manifest)
    for ngr in sorted(r for r in refs if r.startswith("S")) + RULINGS:
        for lang in ["rus", "kaz"]:
            doc(ngr, lang, manifest)
    mpath.write_text(json.dumps(dict(sorted(manifest.items())), ensure_ascii=False, indent=1))
    print(len(manifest), "files")


if __name__ == "__main__":
    main()
