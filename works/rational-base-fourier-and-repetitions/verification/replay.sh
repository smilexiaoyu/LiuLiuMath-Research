#!/usr/bin/env bash
set -euo pipefail
: "${LEAN436:?Set LEAN436 to a Lean 4.36.0 executable.}"
: "${LEAN_DEPS_PATH:?Set LEAN_DEPS_PATH to the colon-separated prebuilt pinned dependencies.}"
: "${REPLAY_OUTPUT:?Set REPLAY_OUTPUT to a fresh empty output directory.}"
root="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$REPLAY_OUTPUT"
test -z "$(ls -A "$REPLAY_OUTPUT")"
export LEAN_PATH="$REPLAY_OUTPUT:$LEAN_DEPS_PATH"
export TMPDIR="$REPLAY_OUTPUT"
"$LEAN436" --version
while IFS= read -r module; do
  test -n "$module"
  echo "START $module"
  budget=2600
  if [[ "$module" = RBJointDynamics.lean ]]; then budget=3050; fi
  "$LEAN436" -j 1 -M "$budget" -o "$REPLAY_OUTPUT/${module%.lean}.olean" "$root/source/$module"
  echo "PASS $module"
done < "$root/audit/module-order.txt"
for check in RBFullAnalysisAudit RBFullDynamicsAudit RBFullRepetitionAudit; do
  budget=2600
  if [[ "$check" = RBFullDynamicsAudit ]]; then budget=3050; fi
  "$LEAN436" -j 1 -M "$budget" --trust=0 "$root/source/$check.lean"
  echo "PASS trust=0 $check"
done
