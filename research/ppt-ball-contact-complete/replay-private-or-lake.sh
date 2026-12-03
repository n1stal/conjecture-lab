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
  if [[ "$f" == "SaturatingNormal.lean" || "$f" == "ContactShapes.lean" ]]; then
    python3 - "$out/current.log" "$f" <<'TESTAXIOMS'
import re,sys
names={'ContactShapes.lean':['contact_pure_or_transpose_hole'], 'SaturatingNormal.lean':['saturating_blockPositive_structure','physical_saturating_normal']}[sys.argv[2]]
for n in names:
  q=re.search(r"'PPTBoundary\."+n+r"' depends on axioms: \[([^\]]*)\]",open(sys.argv[1]).read())
  assert q and {x.strip() for x in q.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},n
TESTAXIOMS
  fi
  if [[ "$f" == "EntangledHole.lean" || "$f" == "ExactContact.lean" || "$f" == "MetricContact.lean" ]]; then
    python3 - "$out/current.log" "$f" <<'TESTCONTACT'
import re,sys
names={'EntangledHole.lean':['entangled_hole_psd_neighborhood'],'ExactContact.lean':['PPT_entangled_GurvitsBarnum_contact_exact','strict_PPT_entangled_GurvitsBarnum_contact_exact'],'MetricContact.lean':['closest_ordinary_PPT_entangled_HS_locus']}[sys.argv[2]]
for n in names:
  q=re.search(r"'PPTBoundary\."+n+r"' depends on axioms: \[([^\]]*)\]",open(sys.argv[1]).read())
  assert q and {x.strip() for x in q.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},n
TESTCONTACT
  fi
done < Modules.txt
echo "PASS: all modules checked, including exact ordinary and strict-PPT contact, physical Hilbert–Schmidt locus and entangled-hole neighborhood, standard three axioms only."
