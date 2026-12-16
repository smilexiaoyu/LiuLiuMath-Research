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

def load():
    cfg = json.loads((ROOT / "catalog.yaml").read_text(encoding="utf-8"))
    if cfg.get("schema_version") != 1:
        raise ValueError("unsupported catalog schema")
    ids = set()
    for x in cfg["works"]:
        ident = x["id"]
        if ident in ids or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", ident):
            raise ValueError(f"duplicate or invalid work identifier: {ident}")
        ids.add(ident)
        for field in ("title", "title_zh", "claim", "claim_zh"):
            if not x[field].strip() or any(c in x[field] for c in "|\n"):
                raise ValueError(f"invalid {field} for {ident}")
        if (not x["authors"] or not all(n.isascii() and n.strip() for n in x["authors"])
            or x["proof_state"] != "lean-formalized"):
            raise ValueError(f"missing credit or unsupported proof state: {ident}")
        if x["upstream_state"] not in STATUS:
            raise ValueError(f"unsupported upstream state: {ident}")
        if not (ROOT / "works" / ident / "README.md").is_file():
            raise ValueError(f"missing result page: {ident}")
        if set(x["links"]) != {"document", "proof", "verification"}:
            raise ValueError(f"missing pinned evidence link: {ident}")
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
            u = urlsplit(url)
            parts = u.path.strip("/").split("/")
            if (u.scheme != "https" or u.netloc != "github.com"
                or len(parts) < 4 or parts[2] not in {"tree", "blob"}
                or not re.fullmatch(r"[0-9a-f]{40}", parts[3])):
                raise ValueError(f"evidence is not a full GitHub commit permalink: {url}")
    if not ids:
        raise ValueError("empty catalog")
    return cfg

def evidence_text(work, chinese):
    part = work.get("release_materials")
    status = STATUS[work["upstream_state"]][int(chinese)]
    if part is None:
        return status
    lean = f"Lean {part['lean']}"
    source = ("冻结源码" if part["frozen"] else "复验源码") if chinese else (
              "frozen source" if part["frozen"] else "verification source")
    verification = work["links"]["verification"]
    check = f"[{lean} {source}]({verification})"
    if not part["english_pdf"]:
        return check + ("；本条仅发布源码" if chinese else " (source-only release)")
    paper = "英文 PDF" if chinese else "English PDF"
    return f"[{paper}]({work['links']['document']}) · {check}"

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
        head.append(f"| [{title}](works/{x['id']}/README.md) | {claim} | {status} |")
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
