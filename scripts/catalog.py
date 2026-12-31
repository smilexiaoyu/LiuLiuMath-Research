#!/usr/bin/env python3
"""Validate public work entries and regenerate both overview pages."""
import argparse
import json
import re
import hashlib
import zipfile
from datetime import datetime
from pathlib import Path
from urllib.parse import urlsplit
from citations import synchronize

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/main/"
SITE = "https://smilexiaoyu.github.io/LiuLiuMath-Research/"
AUTHORS = ["Chunqing Liu", "Chuyu Liu"]
RR = "synthetic-arithmetic-cohomology-finite-seam-graphs-riemann-roch"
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
        rich = "repository_deposit_date" in x or "external_submission" in x
        for field in ("title", "claim") + tuple(f for f in ("title_zh", "claim_zh") if not rich or f in x):
            if not x[field].strip() or any(c in x[field] for c in "|\n"):
                raise ValueError(f"invalid {field} for {ident}")
        if (x["authors"] != AUTHORS
            or x["proof_state"] not in PROOF_STATES):
            raise ValueError(f"missing credit or unsupported proof state: {ident}")
        if x["upstream_state"] not in STATUS:
            raise ValueError(f"unsupported upstream state: {ident}")
        if not (ROOT / "works" / ident / "README.md").is_file():
            raise ValueError(f"missing result page: {ident}")
        if rich:
            validate_publication(x, preprints)
            continue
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
            if not pinned_url(url) and not (ident == RR and url == REPO + "works/" + RR + "/verification/REPLAY-850.md" and existing("works/" + RR + "/verification/REPLAY-850.md")):
                raise ValueError(f"evidence is not a full GitHub commit permalink: {url}")
    present = {p.parent.name for p in (ROOT / "works").glob("*/README.md")}
    if ids != present:
        raise ValueError(f"work directories and catalog differ: {sorted(ids ^ present)}")
    if not ids:
        raise ValueError("empty catalog")
    validate_records(cfg)
    return cfg

def evidence_text(work, chinese):
    if "repository_deposit_date" in work:
        l=work["links"]; version=work.get("hexagon_preprint")
        if version is None:
            label=work["evidence_label"].get("zh",work["evidence_label"]["en"]) if chinese else work["evidence_label"]["en"]
            proof = f" · [Lean source ZIP]({l['lean_source']}) · [Verification]({l['verification']})" if "verification_summary" in work else ""
            return f"[{'作者公开预印本' if chinese else 'Author repository preprint'}]({l['repository_preprint']}) · [English PDF]({l['repository_preprint']}manuscript.pdf) · [English TeX source]({l['source']})" + proof + " · " + label
        parts=[f"[Hexagon {'预印本' if chinese else 'preprint'} {version}]({l['hexagon']})",
               f"[{'英文 PDF' if chinese else 'English PDF'}]({l['repository_preprint']}manuscript.pdf)",
               f"[{'英文 TeX 源码' if chinese else 'English TeX source'}]({l['source']})"]
        if "verification_summary" in work:
            parts += [f"[Lean source ZIP]({l['lean_source']})", f"[Verification]({l['verification']})"]
        status=work["evidence_label"]["en"]
        # Rich entries use the validated current English proof status, even in
        # Chinese navigation: the historical translated label may lag acceptance.
        if work["proof_state"]=="paper-only":
            status=records_by_version()[version]["scope_note"]
        elif chinese:
            status=work["evidence_label"].get("zh", work["evidence_label"]["en"])
            if not ("六" in status and ("四" in status or "4" in status) and ("两" in status or "二" in status or "2" in status)) and work["verification_summary"].get("semantic_supplements") == 2:
                status=work["evidence_label"]["en"]
        parts.append(status)
        return " · ".join(parts)
    if work["id"] == RR:
        l=work["links"]; version=work["hexagon_preprint"]
        label = ("Lean 4.34.1；1,509 审计根；Lean 与 Lean4Lean 两路完整源码重放，正负控均通过；独立六核验收暂停" if chinese else "Lean 4.34.1; 1,509 audited roots; two complete source replays (Lean and Lean4Lean), both positive and negative controls passed; standalone six-checker acceptance paused")
        return f"[Hexagon {version}](https://hexagonmath.org/{version}) · [English PDF]({l['document']}) · [{label}]({l['verification']})"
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
          "[English](README.md) · [引用](CITATION.cff) · [BibTeX](CITATIONS.bib) · [版本记录](HISTORY.md)",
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
          "[中文](README.zh-CN.md) · [Citation](CITATION.cff) · [BibTeX](CITATIONS.bib) · [Release history](HISTORY.md)",
          "",
          "A public index of mathematical results by Chunqing Liu and Chuyu Liu.",
          "Each entry states its scope and links to pinned evidence. Work pages distinguish",
          "English papers from source-only releases.",
          "",
          "| Result | What this version proves | Evidence |",
        ]
    published=sum(bool(x.get("hexagon_preprint")) for x in cfg["works"])
    head.insert(-1, (f"共 {len(cfg['works'])} 项研究作品，{published} 篇 Hexagon 正式公开预印本。中文仅作导航，论文及投稿源码为英文。" if chinese else f"{len(cfg['works'])} research works; {published} publicly released Hexagon preprints. Public manuscripts and submission sources are English-only."))
    head.insert(-1, "")
    head.append("| --- | --- | --- |")
    for x in cfg["works"]:
        title = x.get("title_zh", x["title"]) if chinese else x["title"]
        claim = x.get("claim_zh", x["claim"]) if chinese else x["claim"]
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

def existing(relative):
    return (ROOT / relative).is_file()

def demand(ok, message):
    if not ok: raise ValueError(message)

def sha(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None

def path_hash(relative, expected):
    demand(sha(expected) and existing(relative), f"bad/missing artifact {relative}")
    p=ROOT/relative
    if p.is_file():
        demand(hashlib.sha256(p.read_bytes()).hexdigest()==expected,f"artifact hash mismatch {relative}")

def safe_text(t):
    return isinstance(t,str) and t.strip() and not re.search(r"(?:/Users/|/Volumes/|/private/|file://|[A-Za-z]:\\)",t)

def timestamp(t):
    try: return datetime.fromisoformat(t.replace("Z","+00:00")).tzinfo is not None
    except (ValueError,AttributeError): return False

def validate_publication(x, seen):
    ident=x["id"]; v=x.get("hexagon_preprint"); published=v is not None
    wid=None
    if published:
        demand(re.fullmatch(r"\d{4}\.\d{5}v[1-9]\d*",v) and v not in seen,f"duplicate/bad publication: {ident}")
        seen.add(v); wid=v.split("v")[0]
    base={"authors","id","title","claim","proof_state","upstream_state","links","external_submission","repository_deposit_date","hexagon_preprint","release_materials","evidence_label"}
    if not published:
        base.discard("hexagon_preprint")
        if "external_submission" not in x: base.discard("external_submission")
    verified="verification_summary" in x
    partial = ident=="integral-homology-realization-nonorientable-nine-manifolds" and x["proof_state"]=="lean-partial"
    glnp1 = ident=="odd-girth-thresholds-isospectral-instability" and x["proof_state"]=="lean-formalized"
    glnp2 = ident=="common-recovery-relabeling-cycle-flow-duality" and x["proof_state"]=="lean-formalized"
    glnp3 = ident=="local-indistinguishability-unbounded-global-stability-gaps" and x["proof_state"]=="lean-formalized"
    smooth_native = ident=="smooth-binary-word-complexity" and x["proof_state"]=="lean-formalized"
    demand(not smooth_native or verified, f"missing SmoothBinary native verification {ident}")
    demand(not (glnp1 or glnp2 or glnp3) or verified,f"missing frozen GLN evidence {ident}")
    demand(published or not verified or partial or glnp1 or glnp2 or glnp3 or smooth_native,f"unsupported unsubmitted proof state {ident}")
    demand(not partial or verified, f"missing native evidence {ident}")
    extra={"verification_summary"} if verified else set()
    demand(set(x)-{"title_zh","claim_zh"}==base|extra and x["upstream_state"]=="in-catalog",f"rich schema mismatch {ident}")
    demand(("title_zh" in x)==("claim_zh" in x), f"incomplete translated navigation {ident}")
    expected={"document":REPO+"docs/research/"+ident+"/manuscript.pdf","source":REPO+"works/"+ident+"/paper/source.zip","repository_preprint":SITE+"research/"+ident+"/","published_paper":SITE+"papers/"+str(wid)+"/","hexagon":"https://hexagonmath.org/"+str(v)}
    if not published:
        expected.pop("published_paper");expected.pop("hexagon")
    if verified:
        expected.update(verification=REPO+"works/"+ident+"/verification/README.md",lean_source=REPO+"works/"+ident+"/verification/lean-source.zip")
    demand(x["links"]==expected,f"wrong rich links {ident}")
    m=x["release_materials"]; keys={"english_pdf","chinese_pdf","english_tex_zip","formalization_status","frozen","sha256","english_only_public_source"}
    if verified: keys|={"lean","lean_source_zip"}
    demand(set(m)==keys and all(m[k] is True for k in ("english_pdf","english_tex_zip","frozen","english_only_public_source")) and m["chinese_pdf"] is False,f"invalid release material {ident}")
    hashes=m["sha256"]
    demand(set(hashes)==({"english_pdf","english_source_zip","lean_source_zip"} if verified else {"english_pdf","english_source_zip"}),f"wrong hash fields {ident}")
    path_hash("docs/research/"+ident+"/manuscript.pdf",hashes["english_pdf"])
    source="works/"+ident+"/paper/source.zip"; path_hash(source,hashes["english_source_zip"])
    if (ROOT/source).is_file():
        with zipfile.ZipFile(ROOT/source) as z:
            demand(z.testzip() is None and any(n.endswith(".tex") for n in z.namelist()), f"invalid source archive {ident}")
            for n in z.namelist():
                demand(not n.startswith(("/", "\\")) and ".." not in Path(n).parts and not re.search(r"(?:^|[-_/.])(?:zh|zh-CN|chinese)(?:[-_/.]|$)",n,re.I),f"non-English/unsafe source path {n}")
                if n.endswith((".tex",".bib")):
                    demand(not re.search(r"[\u3400-\u9fff]",z.read(n).decode("utf-8")),f"Chinese manuscript in source {n}")
    if published:
        e=x["external_submission"]; required={"venue","status","publicly_released","submitted_at_utc","published_at_utc","official_identifier","official_version","source_tree_sha256"}
        optional={"status_observed_at_utc","english_source_zip_sha256","reserved_identifier","reserved_version","reserved_version_url"}
        demand(required<=set(e)<=required|optional and (e["venue"],e["status"],e["publicly_released"],e["official_identifier"],e["official_version"])==("Hexagon","published",True,wid,v),f"wrong publication status {ident}")
        demand(all(timestamp(e[k]) for k in ("published_at_utc","submitted_at_utc")) and sha(e["source_tree_sha256"]),f"wrong submission metadata {ident}")
        for k,value in {"reserved_identifier":wid,"reserved_version":v,"reserved_version_url":expected["hexagon"],"english_source_zip_sha256":hashes["english_source_zip"]}.items():
            demand(k not in e or e[k]==value,f"submission metadata mismatch {ident}:{k}")
    else:
        e=x.get("external_submission")
        if e is not None:
            demand(set(e)=={"venue","status","publicly_released","submitted_at_utc","status_observed_at_utc","english_source_zip_sha256"} and e["venue"]=="Hexagon" and e["status"] in {"processing","compiling","under_review"} and e["publicly_released"] is False and e["english_source_zip_sha256"]==hashes["english_source_zip"] and timestamp(e["submitted_at_utc"]) and timestamp(e["status_observed_at_utc"]),f"bad non-public submission metadata {ident}")
        demand(x["proof_state"]=="paper-only" or partial or glnp1 or glnp2 or glnp3 or smooth_native,f"unpublished paper proof status {ident}")
    r=json.loads((ROOT/"docs/research"/ident/"record.json").read_text())
    status="published" if published else (e["status"] if e else "not-submitted")
    demand(r["title"]==x["title"] and r["authors"]==AUTHORS and r.get("publisher_version")==v and r["publisher_status"]==status and r["proof_state"]==x["proof_state"] and r["formalization_status"]==m["formalization_status"] and r.get("author_pdf_sha256",r.get("pdf_sha256"))==hashes["english_pdf"] and r.get("source_zip_sha256",r.get("source_sha256"))==hashes["english_source_zip"],f"research record mismatch {ident}")
    if not published:
        demand(r.get("external_submission")==e and not r.get("publisher_identifier") and not r.get("publisher_version") and not r.get("published_at"),f"unpublished record exposes official id {ident}")
    if verified and partial:
        q=x["verification_summary"]
        demand(m["lean"]=="4.37.0" and m["lean_source_zip"] is True and m["formalization_status"] in {"native-endpoints-accepted-independent-checks-in-progress","native-endpoints-accepted-independent-checks-paused"},f"invalid native status {ident}")
        demand(r["verification_summary"]==q and (q["modules"],q["historical_modules"],q["current_modules"],q["audit_roots"],q["native_endpoints"],q["route_total"])==(1474,1443,31,222,2,6) and 0<q["positive_routes"]<6 and q["semantic_supplements"]==0 and timestamp(q["snapshot_utc"]) and sha(q["export_sha256"]),f"invalid partial checker evidence {ident}")
        demand(q["lean_source_zip_sha256"]==hashes["lean_source_zip"],f"wrong Lean archive binding {ident}")
        path_hash("works/"+ident+"/verification/lean-source.zip",hashes["lean_source_zip"])
        p=ROOT/"works"/ident/"verification/README.md"
        demand(p.is_file() and hashes["lean_source_zip"] in p.read_text() and "1,474" in p.read_text() and "222" in p.read_text(),f"missing native proof evidence {ident}")
        text=x["evidence_label"]["en"].lower()
        demand("native checker" in text and str(q["positive_routes"])+" of 6" in text and "frozen evidence timestamp" in text,f"wrong partial status {ident}")
    elif verified and smooth_native:
        q=x["verification_summary"]
        demand(m["lean"]=="4.37.0" and m["formalization_status"]=="native-lean-verified" and m["lean_source_zip"] is True,f"wrong SmoothBinary native status {ident}")
        demand(q==r["verification_summary"] and (q["modules"],q["ordinary_build_modules"],q["audit_modules"],q["source_files"],q["audit_roots"])==(237,236,1,237,3416),f"wrong native source/audit counts {ident}")
        demand(q["native_audit_receipt_sha256"]=="67a0c886cf9ef841656557a79e63213e19ce7deeb8cd5d5939ebb0f592084cf4" and q["native_main_receipt_sha256"]=="644f20df890c3923cc68ae052a494845b273732522932cd603198ce4f3795b11" and q["native_guard_receipt_sha256"]=="39c97d08fc13a81de464178f83580f328dedc6cb249f9230228b5514e5dcf6eb" and q["source_lock_sha256"]=="b8c660f2bd5d4cc9792cd9fcf3e2f528df98a16e8445fa64553e4459deee4336",f"wrong native receipt/lock {ident}")
        demand(q["axiom_whitelist"]==["propext","Classical.choice","Quot.sound"] and q["lean_source_zip_sha256"]==hashes["lean_source_zip"],f"wrong native binding {ident}")
        # An actual full large source artifact is stored using Git LFS.
        # Checkout without smudge yields a pointer; bind its exact oid and size.
        artifact=ROOT/"works"/ident/"verification/lean-source.zip"
        demand(artifact.is_file(),f"missing SmoothBinary source {ident}")
        body=artifact.read_bytes()
        pointer=("version https://git-lfs.github.com/spec/v1\n"+"oid sha256:"+hashes["lean_source_zip"]+"\n"+"size 35464790\n").encode()
        demand(hashlib.sha256(body).hexdigest()==hashes["lean_source_zip"] and len(body)==35464790 or body==pointer,f"wrong SmoothBinary LFS archive oid/size {ident}")
        path_hash("works/"+ident+"/verification/NATIVE-VERIFICATION-EN.json",q["validation_sha256"])
        vdata=json.loads((ROOT/"works"/ident/"verification/NATIVE-VERIFICATION-EN.json").read_text())
        demand(vdata["native_audit_receipt_sha256"]==q["native_audit_receipt_sha256"] and vdata["audit_roots"]==3416 and vdata["status"]=="PASS",f"missing actual native evidence {ident}")
        vtext=(ROOT/"works"/ident/"verification/README.md").read_text()
        demand(hashes["lean_source_zip"] in vtext and "237" in vtext and "3,416" in vtext and "Verified in Lean" in x["evidence_label"]["en"],f"missing native proof label {ident}")
    elif verified:
        demand(x["proof_state"]=="lean-formalized" and re.fullmatch(r"4\.\d+\.\d+",m["lean"]) and m["lean_source_zip"] is True,f"invalid verified status {ident}")
        q=x["verification_summary"]
        demand(r["verification_summary"]==q and all(type(q[k]) is int and q[k]>0 for k in ("modules","audit_roots")) and q["positive_routes"]==6 and all(type(q[k]) is int and q[k]>=0 for k in ("guarded_pass","semantic_supplements")) and q["guarded_pass"]+q["semantic_supplements"]==6 and type(q["original_fail_preserved"]) is bool and (not q["semantic_supplements"] or q["original_fail_preserved"]) and sha(q["export_sha256"]),f"invalid route receipt {ident}")
        n=q["semantic_supplements"]
        allowed_status={"accepted-full-six"} if n==0 else {"accepted-with-signed-exact-semantic-supplements"}
        if n==2: allowed_status.add("accepted-with-two-signed-exact-semantic-supplements")
        if glnp1:
            allowed_status={"accepted-with-four-exact-diagnostic-supplements"}
            demand((q["modules"],q["source_files"],q["audit_roots"],q["guarded_pass"],n)==(93,94,156,2,4) and q["original_fail_preserved"] is True and q["rollup_receipt_sha256"]=="763c8e8939f69738d43b376ad82e258abad5b319516c347f785128cafaa88632" and q["export_sha256"]=="db1e0cec5ac736fbc3b4b0436963515899e9135738fa5916d419d5f24fa89eee",f"GLN-P1 frozen receipt mismatch {ident}")
        if glnp2:
            allowed_status={"accepted-with-two-exact-semantic-supplements"}
            demand((q["modules"],q["source_files"],q["audit_roots"],q["guarded_pass"],n)==(73,73,259,4,2) and q["original_fail_preserved"] is True and q["rollup_receipt_sha256"]=="0ccc07207adf95f488e1375163bb31df989d10b1e19e59c5b4aaaee57161e9c7" and q["export_sha256"]=="364f78a708b9810e4efabe99ed1bc0992c4e7e9f40d59b9bb5791a78c83e5c9d",f"GLN-P2 frozen receipt mismatch {ident}")
        if glnp3:
            allowed_status={"accepted-with-two-exact-semantic-supplements"}
            demand((q["modules"],q["ordinary_build_modules"],q["audit_modules"],q["source_files"],q["audit_roots"],q["guarded_pass"],n)==(84,83,1,84,116,4,2) and q["original_fail_preserved"] is True and q["rollup_receipt_sha256"]=="2487dea03df061a3fcc33e83f656da6d0a332c95605fd4ec240bc252b8859b38" and q["export_sha256"]=="3e9837608f49f73c2c3042a08cc53ce79cc77247489bd5c49f587fcca8079ca4" and q["export_bytes"]==179216904,f"GLN-P3 frozen receipt mismatch {ident}")
        demand(m["formalization_status"] in allowed_status,f"route status/count mismatch {ident}")
        fixed={"2612.10521v1":(205,934),"2612.10575v1":(87,1387)}
        if v in fixed:
            demand((q["modules"],q["audit_roots"])==fixed[v] and (q["guarded_pass"],n)==(4,2) and q["original_fail_preserved"] is True and m["formalization_status"]=="accepted-with-two-signed-exact-semantic-supplements",f"known original acceptance mismatch {ident}")
        demand(q.get("lean_source_zip_sha256",hashes["lean_source_zip"])==hashes["lean_source_zip"],f"wrong Lean archive binding {ident}")
        path_hash("works/"+ident+"/verification/lean-source.zip",hashes["lean_source_zip"])
        p=ROOT/"works"/ident/"verification/README.md"
        demand(p.is_file() and hashes["lean_source_zip"] in p.read_text() and str(q["modules"]) in p.read_text() and (str(q["audit_roots"]) in p.read_text() or f'{q["audit_roots"]:,}' in p.read_text()),f"missing real proof evidence {ident}")
        text=x["evidence_label"]["en"].lower()
        if glnp1:
            demand("six" in text and "positive" in text and "two direct" in text and "four exact diagnostic" in text and "original failures" in text,f"incorrect GLN-P1 2+4 label {ident}")
        elif glnp2:
            demand("six" in text and "positive" in text and "four direct" in text and "two exact semantic" in text and "original diagnostic holds" in text,f"incorrect GLN-P2 4+2 label {ident}")
        elif glnp3:
            demand("six" in text and "positive" in text and "four direct" in text and "two exact semantic" in text and "original diagnostic holds" in text,f"incorrect GLN-P3 4+2 label {ident}")
        else:
            demand(("six" in text or "6" in text) and "positive" in text and (not n or "semantic" in text and "signed" in text),f"helper-only or misleading status {ident}")
        if v in fixed: demand("four" in text and "two" in text,f"incorrect known 4+2 label {ident}")
    else:
        demand(x["proof_state"]=="paper-only" and (m["formalization_status"] in {"not-started","candidate-source-not-compiled","in-progress"} or (ident=="optimal-alphabet-diameters-additive-square-free-words" and m["formalization_status"]=="main-theorem-native-verified" and "Main theorem verified in Lean" in x["evidence_label"]["en"])) and "verification" not in r and "lean_source" not in r,f"paper-only overclaim {ident}")
    demand(set(x["evidence_label"]) in ({"en"},{"en","zh"}) and all(valid_label(t) and safe_text(t) for t in x["evidence_label"].values()),f"bad evidence label {ident}")

def records_by_version():
    r=json.loads((ROOT/"docs/records.json").read_text())["records"]
    return {x["id"].split(":")[1]:x for x in r}

LEGACY_LINK_EXCEPTIONS = {'higher-dimensional-pisot-79': {'document': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/a21066dbd4168be2a9a9a30b53a22c22a229db5a/works/higher-dimensional-pisot-79/README.md', 'proof': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/a21066dbd4168be2a9a9a30b53a22c22a229db5a/works/higher-dimensional-pisot-79/verification/src/OriginalEndpoints.lean#L34', 'verification': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/a21066dbd4168be2a9a9a30b53a22c22a229db5a/works/higher-dimensional-pisot-79/verification'}, 's-adic-pisot-price': {'document': 'https://github.com/smilexiaoyu/price-s-adic-pisot/blob/d2c3a22df13dd44da0e3c0468823c7d31f669667/README.md'}, 's-adic-pisot-common-matrix': {'document': 'https://github.com/smilexiaoyu/price-s-adic-pisot/blob/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification/paper/Prism-EN.pdf'}, 's-adic-pisot-noncommuting': {'document': 'https://github.com/smilexiaoyu/price-s-adic-pisot/blob/fb3cfc6c21cf450e79482daf455fe3bcfefa5234/Prism-Verification/noncommuting-finite/release/Proof-ZH.md'}, 'smooth-binary-word-complexity': {'document': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c7cd64d39ec54f2098ed0f020a1cb860846dec44/works/smooth-binary-word-complexity/paper/smooth-word-complexity.pdf', 'proof': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c7cd64d39ec54f2098ed0f020a1cb860846dec44/works/smooth-binary-word-complexity/verification/README.md', 'verification': 'https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c7cd64d39ec54f2098ed0f020a1cb860846dec44/works/smooth-binary-word-complexity/verification/README.md'}}

def validate_records(cfg):
    works={x["hexagon_preprint"]:x for x in cfg["works"] if x.get("hexagon_preprint")}
    docs=json.loads((ROOT/"docs/records.json").read_text())["records"]
    citations=json.loads((ROOT/"docs/citations.json").read_text())
    rec=records_by_version()
    demand(len(rec)==len(docs)==len(works)==len(citations) and set(rec)==set(works),"record/citation counts or IDs disagree")
    ci={x["archive_location"].split(":")[1]:x for x in citations}
    demand(set(ci)==set(works) and len(ci)==len(citations),"citation IDs mismatch")
    for x in cfg["works"]:
        if not x.get("hexagon_preprint") and "repository_deposit_date" not in x:
            demand(x["links"]==LEGACY_LINK_EXCEPTIONS.get(x["id"]),f"unpublished legacy evidence link changed: {x['id']}")
    home=(ROOT/"docs/index.html").read_text()
    demand(f"All {len(works)} preprints" in home and len(re.findall(r'class="paper-title"',home))==len(works),"homepage count mismatch")
    bib=(ROOT/"docs/citations.bib").read_text()
    for v,x in works.items():
        r=rec[v]; c=ci[v]; wid=v.split("v")[0]
        demand(r["slug"]==x["id"] and r["proof_state"]==x["proof_state"] and r["upstream_state"]==x["upstream_state"] and r["catalog_claim"]==x["claim"],f"stale record {v}")
        demand(r["authors"]==c["author"]==[{"given":"Chunqing","family":"Liu"},{"given":"Chuyu","family":"Liu"}] and c["title"]==r["title"] and c["URL"]==r["record_url"]=="https://hexagonmath.org/"+v,f"wrong official metadata {v}")
        demand(re.search(r"@\w+\{"+re.escape(r["citekey"])+r",",bib) and (f'papers/{wid}/' in home and existing(f"docs/papers/{wid}/index.html") or f'papers/{r["slug"]}/' in home and existing(f"docs/papers/{r['slug']}/index.html")),f"missing paper/citation page {v}")
        for k,link in x["links"].items():
            if k in {"hexagon","published_paper"}: continue
            demand(r["evidence_links"].get(k)==link or LEGACY_LINK_EXCEPTIONS.get(x["id"],{}).get(k)==link,f"wrong evidence link {v}:{k}")
        if "external_submission" in x:
            demand(r["title"]==x["title"] and r["published_at"]==x["external_submission"]["published_at_utc"],f"rich official metadata mismatch {v}")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--root",type=Path,default=ROOT)
    args = p.parse_args()
    globals()["ROOT"]=args.root.resolve()
    cfg = load()
    for name, chinese in [("README.md", False), ("README.zh-CN.md", True)]:
        path = ROOT / name
        rendered = render(cfg, chinese)
        if args.write:
            path.write_text(rendered, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != rendered:
            raise SystemExit(f"{name} is stale; run python3 scripts/catalog.py --write")
    synchronize(ROOT, write=args.write)
    print(f"Catalog {cfg['catalog_version']}: {len(cfg['works'])} entries verified")

if __name__ == "__main__":
    main()
