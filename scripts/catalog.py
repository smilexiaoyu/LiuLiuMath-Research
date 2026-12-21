#!/usr/bin/env python3
"""Validate public work entries and regenerate both overview pages."""
import argparse
import json
import re
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
STATUS = {
    "in-catalog": ("Lean; source in this repository", "Lean；复验源码在本仓"),
    "in-paperlib": ("Lean; included in PaperLib", "Lean；已被 PaperLib 收录"),
    "external-source": ("Lean; external source", "Lean；证明在独立仓库"),
}

PROOF_STATES = {"lean-formalized", "lean-partial", "paper-only"}

def pinned_url(url):
    u = urlsplit(url)
    parts = u.path.strip("/").split("/")
    return (u.scheme == "https" and u.netloc == "github.com" and len(parts) >= 4
            and parts[2] in {"tree", "blob"} and re.fullmatch(r"[0-9a-f]{40}", parts[3]))

def valid_label(text):
    return bool(text.strip()) and not any(c in text for c in "|\n[]")

def load():
    cfg = json.loads((ROOT / "catalog.yaml").read_text(encoding="utf-8"))
    if cfg.get("schema_version") != 1:
        raise ValueError("unsupported catalog schema")
    ids, preprints = set(), set()
    for x in cfg["works"]:
        ident = x["id"]
        if ident in ids or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", ident):
            raise ValueError(f"duplicate or invalid work identifier: {ident}")
        ids.add(ident)
        for field in ("title", "title_zh", "claim", "claim_zh"):
            if not x[field].strip() or any(c in x[field] for c in "|\n"):
                raise ValueError(f"invalid {field} for {ident}")
        if (not x["authors"] or not all(n.isascii() and n.strip() for n in x["authors"])
            or x["proof_state"] not in PROOF_STATES):
            raise ValueError(f"missing credit or unsupported proof state: {ident}")
        if x["upstream_state"] not in STATUS:
            raise ValueError(f"unsupported upstream state: {ident}")
        if not (ROOT / "works" / ident / "README.md").is_file():
            raise ValueError(f"missing result page: {ident}")
        expected_links = {"document"} if x["proof_state"] == "paper-only" else {"document", "proof", "verification"}
        if set(x["links"]) != expected_links:
            raise ValueError(f"missing pinned evidence link: {ident}")
        if x["proof_state"] == "paper-only" and (x.get("release_materials") or x.get("companion_links")):
            raise ValueError(f"unexpected code evidence on a paper-only deposit: {ident}")
        version = x.get("hexagon_preprint")
        if version is not None:
            if not re.fullmatch(r"\d{4}\.\d{5}v[1-9]\d*", version) or version in preprints:
                raise ValueError(f"duplicate or invalid Hexagon version: {ident}")
            preprints.add(version)
        label = x.get("evidence_label")
        if label and (set(label) != {"en", "zh"} or not all(valid_label(t) for t in label.values())):
            raise ValueError(f"invalid evidence label: {ident}")
        for item in x.get("companion_links", []):
            if (set(item) != {"en", "zh", "url"} or not valid_label(item["en"])
                or not valid_label(item["zh"]) or not pinned_url(item["url"])):
                raise ValueError(f"invalid companion evidence: {ident}")
        materials = x.get("release_materials")
        if materials is not None:
            if (x["upstream_state"] != "in-catalog"
                or set(materials) != {"lean", "english_pdf", "frozen"}
                or not re.fullmatch(r"4\.\d+\.\d+", materials["lean"])
                or type(materials["english_pdf"]) is not bool
                or type(materials["frozen"]) is not bool
                or materials["english_pdf"] != x["links"]["document"].endswith(".pdf")):
                raise ValueError(f"invalid release materials for {ident}")
        for url in x["links"].values():
            if not pinned_url(url):
                raise ValueError(f"evidence is not a full GitHub commit permalink: {url}")
    present = {p.parent.name for p in (ROOT / "works").glob("*/README.md")}
    if ids != present:
        raise ValueError(f"work directories and catalog differ: {sorted(ids ^ present)}")
    if not ids:
        raise ValueError("empty catalog")
    return cfg

def evidence_text(work, chinese):
    parts = []
    lang = "zh" if chinese else "en"
    version = work.get("hexagon_preprint")
    if version:
        label = "Hexagon 预印本" if chinese else "Hexagon preprint"
        parts.append(f"[{label} {version}](https://hexagonmath.org/{version})")
    part = work.get("release_materials")
    links = work["links"]
    pdf = "英文 PDF" if chinese else "English PDF"
    if work["proof_state"] == "paper-only":
        parts.extend([f"[{pdf}]({links['document']})", "本仓仅公开论文" if chinese else "paper-only public deposit"])
    elif part is None:
        parts.append(STATUS[work["upstream_state"]][int(chinese)])
    else:
        lean = f"Lean {part['lean']}"
        source = ("冻结源码" if part["frozen"] else "复验源码") if chinese else (
                  "frozen source" if part["frozen"] else "verification source")
        if work["proof_state"] == "lean-partial":
            source = "部分验证与精确复算" if chinese else "partial verification and exact replay"
        check_label = work.get("evidence_label", {}).get(lang, f"{lean} {source}")
        if part["english_pdf"]:
            parts.append(f"[{pdf}]({links['document']})")
        check = f"[{check_label}]({links['verification']})"
        if not part["english_pdf"]:
            check += "；本仓仅发布源码" if chinese else " (GitHub source-only deposit)"
        parts.append(check)
    parts.extend(f"[{item[lang]}]({item['url']})" for item in work.get("companion_links", []))
    return " · ".join(parts)

def render(cfg, chinese):
    if chinese:
        head = [
          "# LiuLiuMath 数学研究成果",
          "",
          "[English](README.md) · [引用](CITATION.cff) · [版本记录](HISTORY.md)",
          "",
          "Chunqing Liu、Chuyu Liu 的数学成果公开目录。",
          "每项列出准确结论、边界及固定复验版本。作品页区分英文论文与源码；仅发布源码的条目不附论文。",
          "",
          "| 成果 | 本版本证明了什么 | 证据状态 |",
        ]
    else:
        head = [
          "# LiuLiuMath Research",
          "",
          "[中文](README.zh-CN.md) · [Citation](CITATION.cff) · [Release history](HISTORY.md)",
          "",
          "A public index of mathematical results by Chunqing Liu and Chuyu Liu.",
          "Each entry states its scope and links to pinned evidence. Work pages distinguish",
          "English papers from source-only releases.",
          "",
          "| Result | What this version proves | Evidence |",
        ]
    head.append("| --- | --- | --- |")
    for x in cfg["works"]:
        title = x["title_zh" if chinese else "title"]
        claim = x["claim_zh" if chinese else "claim"]
        status = evidence_text(x, chinese)
        folder = f"works/{x['id']}"
        name = "README.zh-CN.md" if chinese and (ROOT / folder / "README.zh-CN.md").is_file() else "README.md"
        head.append(f"| [{title}]({folder}/{name}) | {claim} | {status} |")
    head.append("")
    if chinese:
        head.extend(["引用单项成果时，请使用该成果的固定论文或源码链接，而非总仓的 main。",
                     "代码内核核验、上游收录和同行评审是不同的状态。"])
    else:
        head.extend(["Cite each result using the work-specific source and fixed commit on its page.",
                     "Kernel verification and upstream inclusion are distinct from peer review."])
    return "\n".join(head) + "\n"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    cfg = load()
    for name, chinese in [("README.md", False), ("README.zh-CN.md", True)]:
        path = ROOT / name
        rendered = render(cfg, chinese)
        if args.write:
            path.write_text(rendered, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != rendered:
            raise SystemExit(f"{name} is stale; run python3 scripts/catalog.py --write")
    print(f"Catalog {cfg['catalog_version']}: {len(cfg['works'])} entries verified")

if __name__ == "__main__":
    main()
