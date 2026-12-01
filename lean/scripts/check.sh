#!/usr/bin/env bash
# Build the proofs, then fail if any proved theorem depends on an axiom
# other than Lean's standard three (a `sorry` shows up as `sorryAx`).
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
out=$(lake env lean scripts/Axioms.lean)
echo "$out"
bad=$(echo "$out" | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ -n "$bad" ]; then
  echo "error: non-standard axioms: $bad" >&2
  exit 1
fi
if grep -rnwE 'sorry|admit' Ausweg; then
  echo "error: proof holes in Ausweg/" >&2
  exit 1
fi
echo "ok: no sorry, standard axioms only"
