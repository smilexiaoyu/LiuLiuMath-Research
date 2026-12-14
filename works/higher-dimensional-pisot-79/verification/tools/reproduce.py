#!/usr/bin/env python3
"""Restore the exact 7.9 source closure and invoke the frozen Lean rebuild."""
# Copyright (c) 2026 Chunqing Liu, Chuyu Liu. Apache-2.0.
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

def sha(data):
    return hashlib.sha256(data).hexdigest()

def checked(path, want):
    data = path.read_bytes()
    if sha(data) != want:
        raise ValueError(f"SHA-256 mismatch: {path}")
    return data

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dependency-root", type=Path,
                   help="a workspace with the locked external Lake packages")
    p.add_argument("--lean-home", type=Path)
    p.add_argument("--output", required=True, type=Path, help="a new nonexistent path")
    p.add_argument("--prepare-only", action="store_true", help="check bundled source hashes without Lean")
    a = p.parse_args()
    if not a.prepare_only and (not a.dependency_root or not a.lean_home):
        p.error("the reference rebuild needs --dependency-root and --lean-home")
    package = Path(__file__).resolve().parents[1]
    output = a.output.resolve()
    if output == package or package in output.parents:
        raise ValueError("place the build outside the source checkout")
    if output.exists():
        raise ValueError("the output path must not already exist")
    meta = json.loads((package / "vendor-origins.json").read_text())
    lock_bytes = gzip.decompress(checked(package / "source-lock.json.gz", meta["compressed_lock_sha256"]))
    lock = json.loads(lock_bytes)
    bundle = output / "source"
    bundle.mkdir(parents=True)
    for rel, want in lock["files"].items():
        path = Path(rel)
        if path.is_absolute() or ".." in path.parts:
            raise ValueError(f"unsafe snapshot path: {path}")
        dest = bundle / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(checked(package / path, want))
    (bundle / "source-lock.json").write_bytes(lock_bytes)
    print(f"Verified {len(lock['source_build_order'])} Lean source inputs "
          f"({len(lock['files'])} locked files)", flush=True)
    if a.prepare_only:
        return
    dependencies = a.dependency_root.resolve(strict=True)
    lean = a.lean_home.resolve(strict=True)
    subprocess.run([sys.executable, str(bundle / "tools/source_rebuild.py"),
                    "--bundle", str(bundle), "--source-lock-sha256", sha(lock_bytes),
                    "--output", str(output / "build"),
                    "--path-map", f"/__pisot79__/paperlib={dependencies}",
                    "--path-map", f"/__pisot79__/lean={lean}"], check=True)


if __name__ == "__main__":
    main()
