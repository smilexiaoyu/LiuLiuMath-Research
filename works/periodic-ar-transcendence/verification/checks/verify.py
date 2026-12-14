#!/usr/bin/env python3
"""Rebuild the paper from empty outputs and check its closed main proof.

Run after obtaining the pinned dependency artifacts. No dependency is rebuilt,
and no earlier paper output directory is included in the verification search path.
The pinned upstream checkers are used unchanged.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib
import uuid

PIN = "6fbdced1be1cb1154052f19f5ca64052e32dc819"
NS = "Papers.periodic_ar_algebraic_transcendence"
MAIN = NS + ".periodic_ar_transcendence"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def flatten(values: dict, prefix: str = ""):
    for key, value in values.items():
        key = prefix + key
        if isinstance(value, dict):
            yield from flatten(value, key + ".")
        else:
            yield key, value


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paperlib", type=Path)
    parser.add_argument("--dependency-env", type=Path,
                        help="Optional JSON containing PATH and LEAN_PATH for pinned caches")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--skip-replay", action="store_true")
    parser.add_argument("--skip-kernel-hygiene", action="store_true")
    args = parser.parse_args()
    package = Path(__file__).resolve().parents[1]
    hub = (args.paperlib or package / ".lake/packages/PaperLib").resolve()
    out = (args.output or package / ".verification" / uuid.uuid4().hex).resolve()
    out.mkdir(parents=True, exist_ok=False)
    build = out / "build/lib/lean"
    build.mkdir(parents=True)
    logs = out / "logs"
    logs.mkdir()
    env = os.environ.copy()
    if args.dependency_env:
        env.update(json.loads(args.dependency_env.read_text()))
    else:
        toolchain = (package / "lean-toolchain").read_text().strip()
        prefix = subprocess.check_output(
            ["elan", "run", toolchain, "lean", "--print-prefix"], text=True).strip()
        env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env.get("PATH", "")
        paths = [hub / ".lake/build/lib/lean"]
        manifest = json.loads((package / "lake-manifest.json").read_text())
        paths.extend((package / ".lake/packages" / p["name"].strip("«»") /
                      ".lake/build/lib/lean").resolve()
                     for p in manifest["packages"] if p["name"] != "PaperLib")
        paths.append(Path(prefix) / "lib/lean")
        env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    previous_paper = (package / ".lake/build/lib/lean").resolve()
    deps = [p for p in env.get("LEAN_PATH", "").split(os.pathsep)
            if p and Path(p).resolve() != previous_paper]
    env["LEAN_PATH"] = os.pathsep.join([str(build), *deps])
    env["GIT_OPTIONAL_LOCKS"] = "0"
    (out / "environment.json").write_text(json.dumps(
        {k: env[k] for k in ["PATH", "LEAN_PATH", "GIT_OPTIONAL_LOCKS"]}, indent=2))
    receipt: dict = {"main": MAIN, "output": str(out), "checks": [], "status": "RUNNING"}

    def save():
        (out / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(label: str, argv: list[str], *, stdin=None, stdout=None, required=True):
        started = time.monotonic()
        log = logs / (label + ".log")
        with log.open("wb") as stream:
            proc = subprocess.run(argv, cwd=package, env=env, stdin=stdin,
                                  stdout=stdout if stdout is not None else stream,
                                  stderr=stream)
        entry = {"check": label, "command": argv, "exit_code": proc.returncode,
                 "seconds": round(time.monotonic() - started, 3),
                 "status": "PASS" if proc.returncode == 0 else "FAIL", "log": str(log)}
        receipt["checks"].append(entry)
        save()
        print(label, entry["status"], entry["seconds"], flush=True)
        if required and proc.returncode:
            receipt["status"] = "FAIL"
            save()
            raise RuntimeError(f"{label} failed; inspect {log}")
        return log

    pin = subprocess.check_output(["git", "-C", str(hub), "rev-parse", "HEAD"],
                                  text=True, env=env).strip()
    if pin != PIN:
        raise RuntimeError(f"Wrong PaperLib pin: {pin}")
    receipt["paperlib_sha"] = pin
    manifest = json.loads((package / "lake-manifest.json").read_text())
    resolved = {}
    for p in manifest["packages"]:
        location = package / ".lake/packages" / p["name"].strip("«»")
        actual = subprocess.check_output(["git", "-C", str(location), "rev-parse", "HEAD"],
                                         text=True, env=env).strip()
        if actual != p["rev"]:
            raise RuntimeError(f"Dependency pin mismatch: {p['name']}: {actual}")
        resolved[p["name"]] = actual
    receipt["dependency_shas"] = resolved
    run("lean-version", ["lean", "--version"])
    version = (logs / "lean-version.log").read_text()
    if "version 4.36.0," not in version:
        raise RuntimeError("Wrong Lean version")
    sys.path.insert(0, str(hub / "scripts"))
    import lean_source
    relative = subprocess.check_output(["rg", "--files", "Papers"], cwd=package,
                                       text=True).splitlines()
    relative = sorted(p for p in relative if p.endswith(".lean"))
    sources = {p[:-5].replace("/", "."): p for p in relative}
    texts = {m: lean_source.strip_comments_and_strings((package / p).read_text())
             for m, p in sources.items()}
    bad = {m: re.findall(r"\b(?:sorry|admit|axiom|megatheorem|native_decide|unsafe)\b|"
                         r"Lean\.ofReduceBool|\[(?:extern|implemented_by|csimp)\]", s)
           for m, s in texts.items()}
    if any(bad.values()):
        raise RuntimeError(f"Forbidden source constructs: {bad}")
    dependencies = {}
    for m, s in texts.items():
        imports = re.findall(r"^\s*(?:public\s+|private\s+)?import\s+(\S+)", s, re.M)
        dependencies[m] = [i for i in imports if i in sources]
    order, active, done = [], set(), set()

    def visit(m):
        if m in done:
            return
        if m in active:
            raise RuntimeError(f"Cyclic paper imports: {m}")
        active.add(m)
        for d in dependencies[m]:
            visit(d)
        active.remove(m)
        done.add(m)
        order.append(m)

    for module in sources:
        visit(module)
    receipt["modules"] = order
    receipt["source_hashes"] = {p: digest(package / p) for p in relative}
    receipt["package_manifest_sha256"] = digest(package / "lake-manifest.json")
    options = tomllib.loads((package / "lakefile.toml").read_text())["leanOptions"]
    flags = ["-D" + k + "=" + str(v).lower() for k, v in flatten(options)]
    run("source-options", [sys.executable, str(hub / "scripts/check_source_options.py"),
                           *relative])
    run("source-lint", [sys.executable, str(hub / "scripts/fix_lean_lint.py"), "--check",
                        *relative])
    for i, module in enumerate(order):
        artifact = build / (module.replace(".", "/") + ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run(f"build-{i:02d}-{module}", ["lean", *flags, "-o", str(artifact), "-i",
                                      str(artifact.with_suffix(".ilean")), sources[module]])
    run("runLinter", ["lean", "--run", str(hub / "scripts/runLinter.lean"),
                      "--no-build", "--fast-no-workspace", NS])
    module_args = [x for m in order for x in ["--module", m]]
    run("module-system", ["lean", "--run", str(hub / "scripts/ModuleSystem.lean"),
                          *module_args])
    ax_log = run("axioms", ["lean", "--run", str(hub / "scripts/Axioms.lean"), *module_args])
    import formalization_yaml
    used = formalization_yaml.parse_axioms_used_output(ax_log.read_text())
    if used is None or set(used) - STANDARD:
        raise RuntimeError(f"Unpermitted transitive axiom footprint: {used}")
    receipt["axioms"] = used
    # The unmodified upstream pre_commit function parses the actual checker output.
    import pre_commit
    ok, stdout, stderr = pre_commit._sync_standalone_status_axioms(
        package, hub / "scripts", ax_log.read_text())
    (logs / "metadata-stamp.log").write_text(stdout + stderr)
    receipt["metadata_stamp"] = {"validated": ok, "log": str(logs / "metadata-stamp.log")}
    save()
    if not args.skip_kernel_hygiene:
        for i, module in enumerate(order):
            run(f"kernel-hygiene-{i:02d}", ["lean", "--run",
                str(hub / "scripts/KernelCheck.lean"), "--forbid-new-axioms", "--module", module])
    if not args.skip_replay:
        export = out / "main-proof.ndjson"
        with export.open("wb") as f:
            run("main-export", ["leanexport", NS + ".Main", "--", MAIN], stdout=f)
        names, proved, axioms, count = {0: ""}, set(), set(), 0
        with export.open("rb") as f:
            for line in f:
                count += 1
                if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                    continue
                obj = json.loads(line)
                if "in" in obj:
                    node = obj.get("str", obj.get("num"))
                    names[obj["in"]] = ".".join(filter(None, (
                        names[node["pre"]], str(node.get("str", node.get("i"))))))
                elif "thm" in obj and "value" in obj["thm"]:
                    proved.add(names[obj["thm"]["name"]])
                elif "axiom" in obj:
                    axioms.add(names[obj["axiom"]["name"]])
        if MAIN not in proved or axioms - STANDARD:
            raise RuntimeError(f"Incomplete or untrusted proof export: {MAIN in proved}, {axioms}")
        receipt["export"] = {"main_has_proof_body": True, "axioms": sorted(axioms),
                             "sha256": digest(export), "bytes": export.stat().st_size,
                             "lines": count, "theorem_bodies": len(proved)}
        run("lean-kernel-replay", ["leanchecker", "--from-export", str(export)])
        config = out / "nanoda.json"
        config.write_text(json.dumps({"use_stdin": True, "permitted_axioms": sorted(STANDARD),
            "unpermitted_axiom_hard_error": True, "nat_extension": True,
            "string_extension": True, "print_success_message": True, "pp_to_stdout": True}, indent=2))
        with export.open("rb") as f:
            run("independent-nanoda-replay", ["nanoda_bin", str(config)], stdin=f)
        receipt["checker_binaries"] = {name: {"path": shutil.which(name, path=env["PATH"]),
            "sha256": digest(Path(shutil.which(name, path=env["PATH"])))}
            for name in ["lean", "leanexport", "leanchecker", "nanoda_bin"]}
    for p, sha in receipt["source_hashes"].items():
        if digest(package / p) != sha:
            raise RuntimeError(f"Source changed during verification: {p}")
    receipt["status"] = "PASS"
    save()
    print("Verification completed:", out, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
