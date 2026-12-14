#!/usr/bin/env python3
"""Build an immutable snapshot with Lean 4.36.0, trust zero, and audit axioms.

This script never uses the development project's compiled objects. Dependencies
are the exact package revisions in the supplied manifest. A receipt is PASS
only when every source in the snapshot compiles and every requested declaration
passes the explicit axiom audit. It does not certify the semantic adequacy of
the mathematical definitions; that is a separate review obligation.
"""
from pathlib import Path
import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def parse_axioms(raw):
    """Read kernel names, ignoring only printed universe instantiations."""
    normalized = re.sub(r"\.\{[^{}]*\}", "", raw)
    names = {s.strip() for s in normalized.split(",") if s.strip()}
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", n) for n in names):
        raise RuntimeError("malformed axiom output: " + raw)
    if not names <= ALLOW:
        raise RuntimeError("unexpected axioms: " + str(names))
    return names


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def uncomment(text):
    """Erase nested Lean comments, retaining strings and line positions."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                end = len(text)
            out.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            out.append(text[i])
            i += 1
            while i < len(text):
                c = text[i]
                out.append(c)
                i += 1
                if c == "\\" and i < len(text):
                    out.append(text[i])
                    i += 1
                elif c == '"':
                    break
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated Lean comment")
    return "".join(out)


def run(cmd, cwd, env, log, stdin=None):
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, input=stdin, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(p.stdout)
    if p.returncode or re.search(r"\berror(?:\([^\n]*?\))?:", p.stdout):
        raise RuntimeError(f"failed command {cmd[0]}: {log}\n{p.stdout[-7000:]}")
    return p.stdout, round(time.monotonic() - start, 3)


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--packages", type=Path, help="directory of locked Lake dependencies")
    ap.add_argument("--audit", type=Path, default=root / "audit-targets.json")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--parallel", type=int, default=2,
                    help="independent Lean modules to build concurrently (1 to 4)")
    ap.add_argument("--label", default="clean")
    args = ap.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.label):
        raise ValueError("invalid output label")
    if args.parallel not in range(1, 5):
        raise ValueError("parallel module count must be from 1 to 4")
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    folder = root / "Verification" / (stamp + "-" + args.label)
    source, output, logs = folder / "src", folder / "lib", folder / "logs"
    for p in (source, output, logs):
        p.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    receipt = {"status": "INCOMPLETE", "trust_level": 0, "allowed_axioms": sorted(ALLOW),
               "label": args.label, "utc": stamp, "modules": [], "axioms": {}}
    receipt_path = folder / "receipt.json"

    def save():
        receipt["seconds"] = round(time.monotonic() - started, 3)
        receipt_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")

    def record_axioms(result):
        for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result):
            axioms = parse_axioms(raw)
            previous = receipt["axioms"].get(name)
            if previous is not None and previous != sorted(axioms):
                raise RuntimeError("inconsistent axiom output: " + name)
            receipt["axioms"][name] = sorted(axioms)
        for name in re.findall(r"'([^']+)' does not depend on any axioms", result):
            receipt["axioms"][name] = []

    save()
    try:
        toolchain = (root / "lean-toolchain").read_text().strip()
        if toolchain != "leanprover/lean4:v4.36.0":
            raise RuntimeError("the requested toolchain is Lean 4.36.0")
        env = os.environ.copy()
        env["ELAN_TOOLCHAIN"] = toolchain
        version, _ = run([args.lean, "--version"], root, env, logs / "lean-version.log")
        if not re.search(r"Lean \(version 4\.36\.0(?:,|\s)", version):
            raise RuntimeError("unexpected actual Lean version: " + version)
        receipt["lean_version"] = version.strip()
        frozen_path = root / "frozen-manifest.json"
        if frozen_path.exists() and (root / "Baseline").is_dir():
            frozen = json.loads(frozen_path.read_text())
            for entry in frozen["files"]:
                p = root / "Baseline" / entry["path"]
                if digest(p) != entry["sha256"]:
                    raise RuntimeError("frozen baseline changed: " + entry["path"])
            receipt["frozen_baseline"] = {"ref": frozen["ref"], "files": len(frozen["files"]),
                                          "unchanged": True}

        manifest_path = root / "lake-manifest.json"
        if not manifest_path.exists():
            manifest_path = root / "Baseline" / "lake-manifest.json"
        manifest = json.loads(manifest_path.read_text())
        shutil.copy2(manifest_path, folder / "lake-manifest.json")
        receipt["dependency_manifest_sha256"] = digest(manifest_path)
        paths, packages = [str(output)], []
        if args.packages:
            package_root = args.packages.expanduser().resolve()
            for entry in manifest["packages"]:
                packages.append((entry, package_root / entry["name"]))
        else:
            dep_paths = (root / "deps.path").read_text().strip().split(os.pathsep)
            package_by_name = {Path(p).parents[3].name: Path(p).parents[3]
                               for p in dep_paths}
            for entry in manifest["packages"]:
                if entry["name"] not in package_by_name:
                    raise RuntimeError("missing dependency " + entry["name"])
                packages.append((entry, package_by_name[entry["name"]]))
        receipt["dependencies"] = []
        for entry, p in packages:
            rev = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"],
                                          text=True).strip()
            if rev != entry["rev"]:
                raise RuntimeError("wrong locked revision: " + entry["name"])
            dirty = subprocess.check_output(["git", "-C", str(p), "status", "--porcelain",
                                             "--untracked-files=no"], text=True).strip()
            if dirty:
                raise RuntimeError("modified tracked dependency: " + entry["name"])
            compiled = p / ".lake" / "build" / "lib" / "lean"
            # Some pinned Lake tooling packages have no Lean library output.
            # Missing imported libraries still fail the actual compiler run.
            if compiled.is_dir():
                paths.append(str(compiled))
            receipt["dependencies"].append({"name": entry["name"], "rev": rev,
                                              "tracked_clean": True,
                                              "library_cache_present": compiled.is_dir()})
        env["LEAN_PATH"] = os.pathsep.join(paths)

        files = sorted((root / "Formal").glob("*.lean"))
        if not files:
            raise RuntimeError("no project sources")
        names = {p.stem for p in files}
        graph = {}
        for p in files:
            q = source / p.name
            shutil.copy2(p, q)
            text = uncomment(q.read_text())
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", text):
                raise RuntimeError("forbidden construct in " + p.name)
            if re.search(r"set_option\s+(debug\.skipKernelTC|debug\.skipProofs)\s+true", text):
                raise RuntimeError("kernel checking bypass in " + p.name)
            imports = re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", text, re.M)
            dependencies = []
            for line in imports:
                for module in line.split():
                    if module in names:
                        dependencies.append(module)
                    elif not module.startswith(("Mathlib", "Lean", "Std", "Batteries",
                                                "Aesop", "Qq", "ProofWidgets", "ImportGraph")):
                        raise RuntimeError("unaccounted project import " + module)
            graph[p.stem] = sorted(set(dependencies))
        receipt["sources"] = {p.name: digest(p) for p in source.glob("*.lean")}
        order, levels, pending = [], [], set(graph)
        while pending:
            ready = sorted(m for m in pending if set(graph[m]) <= set(order))
            if not ready:
                raise RuntimeError("cyclic project imports: " + repr(sorted(pending)))
            levels.append(ready)
            order.extend(ready)
            pending.difference_update(ready)

        def build(name):
            return run([args.lean, "-j2", "--trust=0", "-o", str(output / (name + ".olean")),
                        str(source / (name + ".lean"))], source, env, logs / (name + ".log"))

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.parallel) as pool:
            for level in levels:
                futures = {pool.submit(build, name): name for name in level}
                for future in concurrent.futures.as_completed(futures):
                    name = futures[future]
                    result, seconds = future.result()
                    record_axioms(result)
                    receipt["modules"].append({"name": name, "seconds": seconds, "exit_code": 0,
                                                "warnings": "warning:" in result})
                    print(f"[{len(receipt['modules'])}/{len(order)}] {name} PASS", flush=True)
                    save()

        audit = json.loads(args.audit.read_text())
        targets = audit["declarations"]
        if not targets or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", n) for n in targets):
            raise RuntimeError("empty or malformed explicit declaration audit")
        audit_code = "".join("import " + n + "\n" for n in order)
        audit_code += "set_option pp.universes true\nset_option pp.fullNames true\n"
        audit_code += "".join("#print axioms " + n + "\n#check @" + n + "\n" for n in targets)
        (folder / "Audit.lean").write_text(audit_code)
        result, _ = run([args.lean, "-j2", "--trust=0", "--stdin"], source, env,
                        logs / "axioms.log", audit_code)
        record_axioms(result)
        if set(targets) - set(receipt["axioms"]):
            raise RuntimeError("missing axiom output: " + repr(set(targets) - set(receipt["axioms"])))
        receipt["audit_scope"] = audit.get("scope", "listed declarations only")
        receipt["theorem_complete"] = bool(audit.get("theorem_complete", False))
        # This flag is a human semantic assertion, not inferred from compilation.
        receipt["status"] = "PASS"
        save()
        (root / "Verification" / "latest.txt").write_text(folder.name + "\n")
        print(json.dumps({k: receipt[k] for k in ("status", "theorem_complete", "seconds")}), flush=True)
    except Exception as exc:
        receipt["status"] = "FAIL"
        receipt["error"] = str(exc)
        save()
        raise


if __name__ == "__main__":
    main()
