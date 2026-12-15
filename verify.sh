#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Set LEAN_PATH to the built pinned Mathlib and dependencies}"
lean_exe="${LEAN_EXE:-lean}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
if grep -En '\b(sorry|admit|axiom|native_decide)\b' ExactDefs.lean Core.lean DensityProof.lean Solution.lean; then exit 1; fi
for f in ExactDefs Core DensityProof Solution; do
  "$lean_exe" -DwarningAsError=true -o "$build/$f.olean" "$f.lean"
done
