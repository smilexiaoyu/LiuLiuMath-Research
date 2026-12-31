#!/usr/bin/env python3
"""Synchronize citations for published, catalogued preprints only.

The existing audited records and global BibTeX/CSL exports are authoritative.
No network calls, new paper IDs, proof-state changes, or manuscript edits.
"""
import argparse
import html
import json
import re
from collections import Counter
from datetime import date
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit

SITE = "https://smilexiaoyu.github.io/LiuLiuMath-Research/"
OFFICIAL = "https://hexagonmath.org/"

def require(ok, message):
    if not ok:
        raise ValueError(message)

class Page(HTMLParser):
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.canonical = []
        self.links = []
        self.feed(source)
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "meta" and a.get("name"):
            self.meta.setdefault(a["name"].lower(), []).append(a.get("content", ""))
        elif tag == "link" and a.get("rel") == "canonical":
            self.canonical.append(a.get("href"))
        elif tag == "a":
            self.links.append(a.get("href"))

def normalized_title(title):
    return " ".join(title.replace("\\(", "").replace("\\)", "").replace("\\times", "×").split())

def make_section(r):
    author = " and ".join(i["given"] + " " + i["family"] for i in r["authors"])
    suggested = f'<p class="suggested-citation">{html.escape(author)}. <cite>{html.escape(r["title"])}</cite>. Hexagon preprint, {r["publication_date"]}. <a href="{html.escape(r["record_url"], quote=True)}">{html.escape(r["id"])}</a>.</p>'
    links = '<p><a href="citation.bib">BibTeX</a> · <a href="citation.json">CSL-JSON</a></p>'
    return suggested, links

def revise_page(source, r, canonical):
    page = Page(source); v = r["id"].split(":", 1)[1]
    require(page.canonical == [canonical], f"{v}: canonical differs")
    pdfs=page.meta.get("citation_pdf_url", [])
    require(len(pdfs)==1 and pdfs[0].startswith(canonical) and pdfs[0].endswith(".pdf"),f"{v}: PDF metadata missing/wrong")
    authors=[i["given"]+" "+i["family"] for i in r["authors"]]
    expected={
        "citation_title":[r["title"]],
        "citation_author":authors,
        "citation_publication_date":[r["publication_date"].replace("-","/")],
        "citation_abstract_html_url":[canonical],
        "citation_pdf_url":pdfs,
        "citation_language":["en"],
        "citation_technical_report_institution":["Hexagon"],
        "citation_technical_report_number":[r["id"]],
    }
    add=[]
    for name, values in expected.items():
        old=page.meta.get(name)
        if old is None:
            add += [f'<meta name="{name}" content="{html.escape(value,quote=True)}">' for value in values]
        else:
            same=old==values
            if name=="citation_title" and len(old)==1:
                same=normalized_title(old[0])==normalized_title(values[0])
            require(same,f"{v}: existing {name} differs: {old!r}")
    # Public bibliographic data only. Keep official preprint as identifier,
    # and the existing mirrored PDF link as an accessible encoding.
    ld={
        "@context":"https://schema.org",
        "@type":"ScholarlyArticle",
        "@id":r["record_url"],
        "url":r["record_url"],
        "mainEntityOfPage":canonical,
        "sameAs":r["record_url"],
        "identifier":r["id"],
        "headline":r["title"],
        "author":[{"@type":"Person","name":n} for n in authors],
        "abstract":r["abstract"],
        "datePublished":r["published_at"],
        "version":str(r["version"]),
        "inLanguage":"en",
        "license":r["license"],
        "isPartOf":{"@type":"DataCatalog","name":"Hexagon","url":OFFICIAL},
        "encoding":[{"@type":"MediaObject","contentUrl":u,"encodingFormat":"application/pdf"} for u in dict.fromkeys([pdfs[0],r["pdf_url"]])],
    }
    # No DOI inferred when the publisher does not supply one.
    if r.get("doi"):
        ld["identifier"]=[r["id"],{"@type":"PropertyValue","propertyID":"DOI","value":r["doi"]}]
    markup='<script type="application/ld+json">\n'+json.dumps(ld,ensure_ascii=False,indent=2).replace("<","\\u003c")+'\n</script>'
    pattern=r'<script\s+type="application/ld\+json"\s*>.*?</script>'
    n=len(re.findall(pattern,source,flags=re.S))
    require(n<=1,f"{v}: multiple JSON-LD records")
    if n:
        source=re.sub(pattern,lambda _:markup,source,count=1,flags=re.S)
    else:
        add.append(markup)
    if add:
        source=source.replace("</head>","\n"+"\n".join(add)+"\n</head>",1)

    suggested, links = make_section(r)
    existing=r'<p class="suggested-citation">.*?</p>'
    if re.search(existing,source,flags=re.S):
        source=re.sub(existing,lambda _:suggested,source,count=1,flags=re.S)
    elif re.search(r'<section>\s*<h2>Cite this preprint</h2>.*?</section>',source,flags=re.S):
        source=re.sub(r'<section>\s*<h2>Cite this preprint</h2>.*?</section>',
            lambda _: '<section id="suggested-citation"><h2>Suggested citation</h2>'+suggested+links+'</section>',source,count=1,flags=re.S)
    elif re.search(r'<h2>Citation and (verification|status|scope)</h2>',source):
        source=re.sub(r'<h2>Citation and (verification|status|scope)</h2>',
            lambda m:'<h2>Suggested citation and '+m.group(1)+'</h2>'+suggested,source,count=1)
    else:
        insert='<section id="suggested-citation"><h2>Suggested citation</h2>'+suggested+links+'</section>'
        target="</main>" if "<footer>" not in source else "<footer>"
        require(target in source,f"{v}: no insertion point")
        source=source.replace(target,insert+target,1)
    page=Page(source)
    for href in ("citation.bib","citation.json"):
        if href not in page.links:
            source=source.replace(suggested,suggested+f'<p><a href="{href}">{"BibTeX" if href.endswith(".bib") else "CSL-JSON"}</a></p>',1)
    require(source.count('class="suggested-citation"')==1,f"{v}: duplicate/missing suggested citation")
    page=Page(source)
    for name, values in expected.items():
        actual=page.meta.get(name)
        require(actual==values or (name=="citation_title" and len(actual or [])==1 and normalized_title(actual[0])==normalized_title(values[0])),f"{v}: invalid output {name}")
    require("citation.bib" in page.links and "citation.json" in page.links,f"{v}: incomplete citation downloads")
    require(len(re.findall(pattern,source,flags=re.S))==1,f"{v}: JSON-LD missing")
    return source

def synchronize(root, write=False):
    root=Path(root)
    records=json.loads((root/"docs/records.json").read_text())["records"]
    citations=json.loads((root/"docs/citations.json").read_text())
    bib=(root/"docs/citations.bib").read_text()
    entries=re.findall(r"(?ms)^@\w+\{[^,]+,.*?^\}\n?",bib)
    by_key={entry.split("{",1)[1].split(",",1)[0]:entry.rstrip()+"\n" for entry in entries}
    cj={c["id"]:c for c in citations}
    require(len(records)==len(cj)==len(entries)==len(by_key),"global citation counts disagree")
    require(len({r["id"] for r in records})==len(records),"duplicate official records")
    changes=[]
    def ensure(path, content):
        old=path.read_text(encoding="utf-8") if path.is_file() else None
        if old!=content:
            changes.append(str(path.relative_to(root)))
            if write:
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text(content,encoding="utf-8")
    ensure(root/"CITATIONS.bib",bib)
    home=root/"docs/index.html"
    h=home.read_text(encoding="utf-8")
    h=h.replace('<a href="citations.bib">Download BibTeX</a>','<a href="citations.bib">Download all BibTeX citations</a>',1)
    ensure(home,h)
    for r in records:
        hid=r["hexagon_id"]; v=f'{hid}v{r["version"]}'
        require(re.fullmatch(r"\d{4}\.\d{5}v[1-9]\d*",v) and r["id"]=="hexagon:"+v and r["record_url"]==OFFICIAL+v and r["pdf_url"]==OFFICIAL+"pdf/"+v,f"unverified citation identifier {v}")
        require(r["authors"]==[{"given":"Chunqing","family":"Liu"},{"given":"Chuyu","family":"Liu"}] and r["language"]=="en",f"{v}: unsupported public authors/language")
        require(date.fromisoformat(r["publication_date"]).isoformat()==r["published_at"][:10],f"{v}: date mismatch")
        ref=cj[r["citekey"]]; entry=by_key[r["citekey"]]
        require(ref["archive_location"]==r["id"] and ref["URL"]==r["record_url"] and ref["title"]==r["title"] and ref["author"]==r["authors"],f"{v}: global CSL metadata mismatch")
        require(r["record_url"] in entry and r["id"] in entry,f"{v}: global BibTeX version mismatch")
        d=root/"docs/papers"/hid
        if not (d/"index.html").exists():
            d=root/"docs/papers"/r["slug"]
        require((d/"index.html").is_file(),f"{v}: missing public paper page")
        canonical=SITE+"papers/"+d.name+"/"
        ensure(d/"index.html",revise_page((d/"index.html").read_text(encoding="utf-8"),r,canonical))
        ensure(d/"citation.bib",entry)
        ensure(d/"citation.json",json.dumps(ref,ensure_ascii=False,indent=2)+"\n")
    if changes and not write:
        raise SystemExit("Citation assets stale; run python3 scripts/catalog.py --write: "+", ".join(changes))
    print(f"Citation assets: {len(records)} published records; {len(changes)} generated updates")
    return changes

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument("--write",action="store_true")
    a=p.parse_args(); synchronize(a.root,a.write)
