#!/usr/bin/env bash
# Build the proofs with warnings as errors, then audit every declaration in
# Ausweg.* (scripts/Axioms.lean): any axiom beyond Lean's standard three,
# including sorryAx, fails. Also reject `sorry`/`admit` text outright.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build   # warnings are errors (lakefile.toml)
lake env lean scripts/Axioms.lean
if grep -rnwE 'sorry|admit' Ausweg Ausweg.lean; then
  echo "error: proof holes in Ausweg/" >&2
  exit 1
fi
echo "ok: no sorry, standard axioms only"
