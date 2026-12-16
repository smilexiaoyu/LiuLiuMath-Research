#!/usr/bin/env python3
"""Replay the source snapshot with the pinned Lean toolchain and Lake dependencies."""
from __future__ import annotations

import argparse
import concurrent.futures
from collections import defaultdict
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parent
VENDOR = Path("vendor/differential-geometry")
SOURCE_ROOTS = (Path("RauzyN4"), Path("N4SurfacePort"), VENDOR / "DifferentialGeometry")
PLAN = ROOT / "replay-plan.json"
SOURCE_LOCK = ROOT / "SOURCE_SHA256.json"
LAKE_LOCK = ROOT / "lake-manifest.json"
TOOLCHAIN_ID = "leanprover/lean4:v4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PRODUCER = "RauzyN4.PinnedLoopCertified"
CONSUMER = "RauzyN4.PinnedLoopCompatible"
TARGET = "RauzyN4.OriginalClosedThreeBallCertified"
AXIOMS = r"\[\s*propext,\s*Classical\.choice,\s*Quot\.sound\s*\]"
TARGET_DECLARATION = TARGET + ".originalTile_closedThreeBall"


def check(value: bool, message: str) -> None:
    if not value:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def output(*args: str, cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def lean_library() -> Path:
    check((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN_ID, "Wrong toolchain lock")
    version = output("lean", "--version")
    check(re.search(r"version 4\.33\.1\b", version) is not None and LEAN_COMMIT in version,
          "Use the pinned official Lean 4.33.1 release")
    core = (Path(output("lean", "--print-prefix")) / "lib" / "lean").resolve()
    check((core / "Lean.olean").is_file(), "Lean distribution is incomplete")
    return core


def validate_sources():
    plan = json.loads(PLAN.read_text())
    fingerprints = json.loads(SOURCE_LOCK.read_text())
    order = plan["order"]
    index = {module: i for i, module in enumerate(order)}
    check(len(order) == len(index) == len(fingerprints) == 3870, "Incomplete source plan")
    check(set(index) == set(plan["imports"]) == set(plan["semantic_args"]), "Plan sets disagree")
    paths = {}
    for folder in SOURCE_ROOTS:
        for path in sorted((ROOT / folder).rglob("*.lean")):
            relative = path.relative_to(ROOT)
            module_path = relative.relative_to(VENDOR) if folder.is_relative_to(VENDOR) else relative
            module = ".".join(module_path.with_suffix("").parts)
            check(module not in paths and not path.is_symlink() and path.resolve().is_relative_to(ROOT),
                  f"Invalid source path: {relative}")
            check(sha256(path) == fingerprints.get(module_path.as_posix()), f"Source digest mismatch: {relative}")
            paths[module] = relative
    check(set(paths) == set(index), "Lean source set differs from the verified plan")
    # The consumer loads the producer's compiled module dynamically, so the edge
    # does not follow from Lean imports. It is part of the verified build plan.
    check(PRODUCER in plan["imports"][CONSUMER], "Missing dynamic producer edge")
    reverse = defaultdict(list)
    pending = {}
    permitted = {"-DautoImplicit=false", "-DmaxSynthPendingDepth=3"}
    for module in order:
        deps = set(plan["imports"][module]) & index.keys()
        check(all(index[dep] < index[module] or (module, dep) == (CONSUMER, PRODUCER) for dep in deps),
              f"Unexpected dependency order: {module}")
        check(set(plan["semantic_args"][module]) <= permitted, f"Unexpected Lean options: {module}")
        pending[module] = len(deps)
        for dep in deps:
            reverse[dep].append(module)
    check(all(m in index for m in (TARGET, PRODUCER, CONSUMER)), "Proof entry point missing")
    return plan, paths, index, reverse, pending


def get_packages():
    manifest = json.loads(LAKE_LOCK.read_text())
    package_dir = ROOT / manifest["packagesDir"]
    check(package_dir == ROOT / ".lake" / "packages", "Unexpected Lake package directory")
    seen = set()
    packages = []
    for dep in manifest["packages"]:
        tag = dep["name"]
        url = urlparse(dep["url"])
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", tag) is not None and tag not in seen
              and dep["type"] == "git"
              and url.scheme == "https" and url.netloc == "github.com"
              and re.fullmatch(r"[0-9a-f]{40}", dep["rev"]) is not None,
              f"Unexpected Lake package entry: {tag}")
        seen.add(tag)
        packages.append((package_dir / tag, dep["url"], dep["rev"]))
    return packages


def validate_package(path: Path, url: str, revision: str) -> None:
    check((path / ".git").exists(), f"Missing locked Lake dependency: {path.name}; run --prepare")
    check(output("git", "remote", "get-url", "origin", cwd=path) == url
          and output("git", "rev-parse", "HEAD", cwd=path) == revision
          and not output("git", "status", "--porcelain", "--untracked-files=no", cwd=path),
          f"Existing Lake dependency does not match the clean locked revision: {path.name}")


def prepare() -> None:
    lean_library()
    digest = sha256(LAKE_LOCK)
    for path, url, rev in get_packages():
        if not (path / ".git").exists():
            # Never replace unrelated files or an existing differently pinned checkout.
            path.mkdir(parents=True, exist_ok=True)
            check(not any(path.iterdir()), f"Expected an empty dependency folder: {path.name}")
            subprocess.run(["git", "init", "-q"], cwd=path, check=True)
            subprocess.run(["git", "remote", "add", "origin", url], cwd=path, check=True)
            subprocess.run(["git", "fetch", "-q", "--depth=1", "origin", rev], cwd=path, check=True)
            subprocess.run(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], cwd=path, check=True)
        validate_package(path, url, rev)
    subprocess.run(["lake", "exe", "cache", "get"], cwd=ROOT, check=True)
    check(sha256(LAKE_LOCK) == digest, "Lake modified its dependency lock")
    for path, url, rev in get_packages():
        validate_package(path, url, rev)


def proof_environment(objects: Path):
    core = lean_library()
    dependencies = get_packages()
    for path, url, rev in dependencies:
        validate_package(path, url, rev)
        # Cli is pinned as a Lake dependency but contributes no compiled
        # module to this proof. Mathlib's cache does not have to build it.
        check(path.name == "Cli" or (path / ".lake/build/lib/lean").is_dir(),
              f"Missing dependency cache: {path.name}; run --prepare")
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [
        objects, *(path / ".lake/build/lib/lean" for path, _, _ in reversed(dependencies)), core,
    ])
    # Neither the user's Lean search path nor this project's Lake output is used.
    return env


def build_one(module, path, flags, objects, log, env):
    obj = objects.joinpath(*module.split(".")).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "--threads=2" if module == PRODUCER else "--threads=1", *flags]
    if path.is_relative_to(VENDOR):
        cmd.append("--root=" + str(VENDOR))
    cmd += ["-o", str(obj), str(path)]
    with log.open("w", encoding="utf-8") as report:
        subprocess.run(cmd, cwd=ROOT, env=env, stdout=report, stderr=subprocess.STDOUT,
                       check=True, timeout=7200)
    check(obj.is_file(), f"Lean did not produce an object: {module}")
    log.with_suffix(".ok").write_text(sha256(obj) + "\n")
    return module


def certify_logs(log_for):
    p = log_for(PRODUCER).read_text()
    c = log_for(CONSUMER).read_text()
    t = log_for(TARGET).read_text()
    check("PINNED_LOOP_TARGET_ACCEPTED" in p and "PINNED_COMPATIBLE_TARGET_ACCEPTED" in c,
          "Missing producer or consumer acceptance")
    check("EXACT_ORIGINAL_TOPOLOGICAL_CLOSED_BALL_CONSUMER_PASS" in t
          and re.search(r"^FINAL_UNPAID_AXIOMS 0$", t, flags=re.M) is not None
          and re.search(r"'" + re.escape(TARGET_DECLARATION) + r"' depends on axioms:\s*" + AXIOMS, t),
          "Main theorem or standard-axiom check did not pass")


def replay(plan, paths, index, reverse, pending, work: Path, jobs: int) -> None:
    check(work != ROOT and all(not work.is_relative_to(ROOT / r) for r in SOURCE_ROOTS)
          and not work.is_relative_to(ROOT / ".lake"), "Choose a fresh independent work directory")
    check(not work.exists(), f"Choose a fresh replay directory (the path already exists): {work}")
    objects = work / "objects"
    env = proof_environment(objects)
    work.mkdir()
    logs = work / "logs"
    logs.mkdir()

    def log_for(module):
        return logs / f"{index[module]:04}.log"

    flags = plan["semantic_args"]
    order = plan["order"]
    ready = [index[module] for module in order if pending[module] == 0]
    heapq.heapify(ready)
    count = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while active or ready:
            while ready and len(active) < jobs:
                module = order[heapq.heappop(ready)]
                active[pool.submit(build_one, module, paths[module], flags[module],
                                   objects, log_for(module), env)] = module
            done, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
            for item in done:
                module = active.pop(item)
                try:
                    item.result()
                except Exception as ex:
                    raise RuntimeError(f"Rebuild failed for {module}; see {log_for(module)}") from ex
                for later in reverse[module]:
                    pending[later] -= 1
                    if pending[later] == 0:
                        heapq.heappush(ready, index[later])
                count += 1
                if count % 25 == 0 or count == len(order):
                    print(f"Compiled {count}/{len(order)}", flush=True)
    check(count == len(order), "The source build did not reach every module")
    certify_logs(log_for)
    print("FULL_CLEAN_REPLAY_PASS", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-sources", action="store_true", help="verify the source and plan without Lean")
    mode.add_argument("--prepare", action="store_true", help="fetch the locked Lake dependencies and Mathlib cache")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--work-dir", type=Path, default=ROOT / ".replay")
    args = parser.parse_args()
    check(args.jobs > 0, "--jobs must be at least 1")
    plan, paths, index, reverse, pending = validate_sources()
    print(f"SOURCE_FINGERPRINTS_OK {len(paths)}", flush=True)
    if args.check_sources:
        return
    if args.prepare:
        prepare()
        return
    replay(plan, paths, index, reverse, pending, args.work_dir.resolve(), args.jobs)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError, subprocess.SubprocessError) as err:
        sys.exit(str(err))

