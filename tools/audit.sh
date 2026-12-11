#!/bin/sh
cd "$(dirname "$0")/.."
if grep -rnE '\bsorry\b|native_decide|^\s*axiom\b|implemented_by' AtaZan | grep -v 'Law.lean:.*implemented_by evalOnUnsafe' | grep -v '^AtaZan/Lang.lean:.*implemented_by'; then echo "found the above"; exit 1; fi
tools/lean.sh "lake build && lake env lean Audit.lean"
