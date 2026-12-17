#!/bin/sh
# Run with lake env ./scripts/check.sh or set LEAN_PATH to built dependency roots.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .build
build=$(mktemp -d "$PWD/.build/check.XXXXXX")
mkdir -p "$build/R4"
cp AntSolution.lean Lean/*/*.lean verification/*.lean lean-toolchain "$build/"
cp Lean/Core/R4/*.lean "$build/R4/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
mods="Specification R4/Model R4/States R4/Geometry R4/Fold R4/Recurrence R4/Rate
R4/Strip R4/Exponential R4 Bridge Existence R4/Walk R4/Paths R4/Moment R4/Center
R4/Sweep R4/Clock R4/Price R4/Sharp R4/Binary R4/Even R4/Attain R4/Faces Solution
Nonlinear Transfer Base Area Axes Lower Upper OddSpec Formula ExactOdd Prices Closed Combined
Comparison Rigidity AntRigidity Registers AntSolution"
for mod in $mods; do
  echo "Building $mod"
  lean --exitOnPanic -o "$mod.olean" "$mod.lean"
done
lean --exitOnPanic -o AuditResults.olean AuditResults.lean
lean --exitOnPanic --run ReplayAll.lean
if [ -n "${LEAN4LEAN:-}" ]; then
  # Export the fully qualified audit targets and their dependencies.
  export LEAN_ABORT_ON_PANIC=1
  targets=$(awk '/^#print axioms /{print $3}' AuditResults.lean)
  test -n "$targets"
  "$(lean --print-prefix)/bin/leanexport" AuditResults -- $targets > audit.ndjson
  "$LEAN4LEAN" --import audit.ndjson
  echo "Lean4Lean accepted the audit export."
fi
