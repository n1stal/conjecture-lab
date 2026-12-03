#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out:$HLAB_MATHLIB_LEAN_PATH"
echo "Lean: $("$HLAB_LEAN_BIN" --version)"
while IFS= read -r f; do
  echo "Checking $f"
  mkdir -p "$(dirname "$out/$f")"
  "$HLAB_LEAN_BIN" -DwarningAsError=true -o "$out/${f%.lean}.olean" "$f" | tee "$out/current.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|warning:|^error' "$out/current.log"; then exit 1; fi
  if [[ "$f" == "BallInfimum.lean" ]]; then
    python3 - "$out/current.log" <<'PY'
import re,sys
r=open(sys.argv[1]).read()
for n in ('classical_separable_of_purity','actual_PPT_entangled_purity_infimum','actual_PPT_entangled_HS_distance_infimum'):
    q=re.search(r"'PPTBoundary\."+n+r"' depends on axioms: \[([^]]*)\]",r)
    assert q and {i.strip() for i in q.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'}, (n,q)
PY
  fi
done < Modules.txt
echo "PASS: all modules checked; both actual sharp infima and classical lower bound use only the three standard axioms."
