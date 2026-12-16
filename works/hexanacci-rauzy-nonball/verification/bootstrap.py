#!/usr/bin/env python3
# Adapted from the authors' Apache-2.0 Pentanacci verifier for the Hexanacci package.
"""Prepare the pinned public dependency cache, then replay and compile the proof."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LOCK = json.loads((ROOT / "dependency-manifest.json").read_text(encoding="utf-8"))
TOOLCHAIN = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
MATHLIB = next(pkg for pkg in LOCK["packages"] if pkg["name"] == "mathlib")
NAME = "hexanacci_release_verify"


def call(args, cwd, env=None):
    print("+", " ".join(str(s) for s in args), flush=True)
    subprocess.run(args, cwd=cwd, env=env, check=True)


def checked_packages(packages):
    for pkg in LOCK["packages"]:
        repo = packages / pkg["name"]
        actual = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
        ).strip()
        if actual != pkg["rev"]:
            raise SystemExit("Wrong locked revision: " + pkg["name"])
    print("Matched all", len(LOCK["packages"]), "Git commit pins.", flush=True)


def cache_inputs():
    modules = set()
    for file in (ROOT / "RauzyNonball").rglob("*.lean"):
        modules.update(re.findall(
            r"(?m)^(?:(?:public|private|meta) +)*import +(Mathlib(?:\.[\w]+)*)\b",
            file.read_text(encoding="utf-8"),
        ))
    if not modules:
        raise SystemExit("No Mathlib imports found.")
    return sorted(modules)


def checked_objects(packages):
    lib = packages / "mathlib" / ".lake" / "build" / "lib" / "lean"
    missing = [m for m in cache_inputs()
               if not (lib / (m.replace(".", "/") + ".olean")).is_file()]
    if missing:
        raise SystemExit(f"Pinned Mathlib has {len(missing)} missing direct-import objects "
                         f"(e.g. {missing[0]}). Use the official cache or a complete pinned set.")


def content(path, expected):
    if path.exists():
        if path.read_text(encoding="utf-8") != expected:
            raise SystemExit("Not the pinned bootstrap workspace: " + str(path))
    else:
        path.write_text(expected, encoding="utf-8")


def prepare(workspace):
    workspace.mkdir(parents=True, exist_ok=True)
    manifest = dict(LOCK, name=NAME)
    content(workspace / "lean-toolchain", TOOLCHAIN + "\n")
    content(workspace / "lake-manifest.json", json.dumps(manifest, indent=2) + "\n")
    content(workspace / "lakefile.toml",
            f'name = "{NAME}"\nversion = "0.1.0"\n'
            f'\n[[require]]\nname = "mathlib"\nscope = "{MATHLIB["scope"]}"\n'
            f'git = "{MATHLIB["url"]}"\nrev = "{MATHLIB["rev"]}"\n')
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_ABORT_ON_PANIC",
                "ELAN_TOOLCHAIN", "LAKE_PKG_URL_MAP", "MATHLIB_CACHE_GET_URL",
                "MATHLIB_CACHE_USE_CLOUDFLARE", "MATHLIB_CACHE_FROM"):
        env.pop(key, None)
    env["MATHLIB_CACHE_DIR"] = str(workspace / "download-cache")
    for binary in ("git", "lake", "lean", "curl"):
        if shutil.which(binary, path=env.get("PATH")) is None:
            raise SystemExit("Missing " + binary + "; see the README.")
    # Loading the pinned manifest clones the exact commits without 'lake update'.
    call(["lake", "env", "lean", "--version"], workspace, env)
    packages = workspace / ".lake" / "packages"
    checked_packages(packages)
    # Download the official cache for the import closure only. No foreign
    # fork scopes, unsafe mode, mirrored URLs, or dependency rebuild fallback.
    call(["lake", "exe", "cache", "get", *cache_inputs()], workspace, env)
    checked_packages(packages)
    return packages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--workspace", type=Path, help="isolated public download/build workspace")
    mode.add_argument("--packages", type=Path, help="existing trusted, pinned prebuilt .lake/packages")
    parser.add_argument("--out", type=Path, help="new project output directory")
    parser.add_argument("--jobs", type=int, default=2, choices=(1, 2, 3, 4))
    args = parser.parse_args()
    if sys.version_info < (3, 9):
        raise SystemExit("Python >=3.9 is required.")
    out = args.out.resolve() if args.out else None
    if out is not None and out.exists():
        raise SystemExit("Give a new output directory: " + str(out))
    call([sys.executable, str(ROOT / "replay.py")], ROOT)
    if args.packages:
        pkg = args.packages.resolve()
        checked_packages(pkg)
    else:
        work = (args.workspace.resolve() if args.workspace
                else Path(tempfile.mkdtemp(prefix="hexanacci-deps-")).resolve())
        print("Dependency workspace:", work, flush=True)
        pkg = prepare(work)
        if out is None:
            out = Path(tempfile.mkdtemp(prefix="project-run-", dir=work)) / "clean"
    checked_objects(pkg)
    cmd = [sys.executable, str(ROOT / "verify.py"), "--packages", str(pkg),
           "--jobs", str(args.jobs)]
    if out is not None:
        cmd += ["--out", str(out)]
    call(cmd, ROOT)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Verification stopped: {exc}") from None
