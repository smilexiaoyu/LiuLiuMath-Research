#!/bin/sh
# Run serially with an installed, pinned Lean compiler. No download, no mathlib.
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in *"version 4.36.0,"*) ;; *) echo 'Lean 4.36.0 required' >&2; exit 2;; esac
out=$(mktemp -d)
export LEAN_PATH="$out"
for module in Primitive Language Transfer Moments AxiomAudit CoreGrowth; do
  lean -j 1 -M 1792 -o "$out/$module.olean" "$module.lean"
done
printf 'Verified auxiliaries only. Compiled modules: %s\n' "$out"
