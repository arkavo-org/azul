#!/usr/bin/env bash
# Checks the axioms of every headline theorem. Run from proofs/tlog after
# `lake build`. Fails if the output of Axioms.lean differs from
# scripts/axioms.expected, or mentions any axiom beyond Lean's standard three.
set -euo pipefail
cd "$(dirname "$0")/.."

actual=$(lake env lean Axioms.lean)

if ! diff -u scripts/axioms.expected <(printf '%s\n' "$actual"); then
  echo "axiom check FAILED: Axioms.lean output differs from scripts/axioms.expected" >&2
  exit 1
fi

if grep -nE 'sorryAx|ofReduceBool|_native|trustCompiler' <<<"$actual" >&2; then
  echo "axiom check FAILED: non-standard axiom" >&2
  exit 1
fi

echo "axiom check passed: $(grep -c 'depends on axioms' <<<"$actual") declarations, standard axioms only"
