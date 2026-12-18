#!/bin/sh
# Builds everything, refuses sorry/admit/axiom, and prints which axioms each proven theorem uses.
set -eu
cd "$(dirname "$0")"; PATH="$HOME/.elan/bin:$PATH"
if grep -nEw 'sorry|admit|axiom|native_decide' -r CairnFormal CairnFormal.lean; then echo "FAILED: see the lines above" >&2; exit 1; fi
lake build --wfail
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
{ echo 'import CairnFormal'; sed -nE 's/^theorem ([A-Za-z0-9_.]+).*/#print axioms Cairn.\1/p' CairnFormal/*.lean; } > "$tmp/Axioms.lean"
out=$(lake env lean "$tmp/Axioms.lean"); echo "$out"
if echo "$out" | tr -d '\n' | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then echo "FAILED: unexpected axiom" >&2; exit 1; fi
echo OK
