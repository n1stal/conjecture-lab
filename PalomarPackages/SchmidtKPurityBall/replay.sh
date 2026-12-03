#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS >/dev/null
bin="${HLAB_LEAN_BIN:-$(command -v lean)}"
if [[ -n "${HLAB_MATHLIB_LEAN_PATH:-}" ]]; then
  deps="$HLAB_MATHLIB_LEAN_PATH"
else
  deps="$(lake env printenv LEAN_PATH)"
fi
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out:$deps"
echo "Lean: $("$bin" --version)"
while IFS= read -r f; do
  echo "Checking $f"
  mkdir -p "$(dirname "$out/$f")"
  "$bin" -j 1 -DwarningAsError=true -o "$out/${f%.lean}.olean" "$f" 2>&1 | tee "$out/current.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|warning:|^error' "$out/current.log"; then exit 1; fi
  if [[ "$f" == "SN2Complete.lean" ]]; then
    python3 - "$out/current.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
for n in ('radial_iff_SN2','radial_closed','strict_twoBP_separator','schmidtTwo_frobenius_radius_two','absolute_schmidtTwo_purity_ball'):
    m=re.search(r"\x27SchmidtTwo\."+n+r"\x27 depends on axioms: \[([^]]*)\]",s)
    assert m and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},n
PY
  fi
  if [[ "$f" == "SNkComplete.lean" ]]; then
    python3 - "$out/current.log" <<'AXCHK'
import re,sys
s=open(sys.argv[1]).read()
for n in ('PSD_SNk_of_dim','schmidtK_frobenius_radius','absolute_schmidtK_purity_ball'):
    m=re.search(r"\x27SchmidtK\."+n+r"\x27 depends on axioms: \[([^]]*)\]",s)
    assert m and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},n
AXCHK
  fi
done < BUILD_ORDER.txt
echo 'Checking Solution.lean'
"$bin" -j 1 -DwarningAsError=true -o "$out/Solution.olean" Solution.lean 2>&1 | tee "$out/current.log"
python3 - "$out/current.log" <<'AXALL'
import re,sys
s=open(sys.argv[1]).read()
assert not re.search(r'sorryAx|Lean.ofReduceBool|warning:|^error',s,re.M)
names=['SchmidtK.PSD_SNk_of_dim','SchmidtK.schmidtK_frobenius_radius','SchmidtK.absolute_schmidtK_purity_ball','SchmidtCollar.strict_schmidt_radius','SchmidtCollar.strict_absolute_schmidt_purity']
for n in names:
    m=re.search(r"'"+re.escape(n)+r"' depends on axioms: \[([^]]*)\]",s)
    assert m and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},n
AXALL
echo 'PASS: complete 157-module closure and Solution, all five principal endpoints use standard three axioms only.' 
