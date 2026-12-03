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
echo 'PASS: complete 158-module closure and Solution, all five principal endpoints use standard three axioms only.' 

# Compare endpoint declarations against a Challenge elaborated with no project
# proof outputs on the load path. Challenge placeholders are intentional.
mkdir -p "$out/challenge"
LEAN_PATH="$deps" "$bin" -j 1 -o "$out/challenge/Challenge.olean" Challenge.lean 2>&1 | tee "$out/challenge.log"
python3 - "$out/challenge.log" <<'CHAL'
import re,sys
s=open(sys.argv[1]).read()
warnings=re.findall(r'^.*warning: (.*)$',s,re.M)
assert len(warnings)==5 and all("declaration uses \'sorry\'" in w for w in warnings), s
assert not re.search(r'^.*error:',s,re.M),s
CHAL
echo "PASS: independent exact Challenge statement elaboration (five intended placeholders)"
if [[ ${CHECK_COMPARATOR:-0} == 1 ]]; then
  export PATH="$(dirname "$bin"):$PATH"
  targets=(Quot Quot.mk Quot.lift Quot.ind SchmidtK.PSD_SNk_of_dim SchmidtK.schmidtK_frobenius_radius SchmidtK.absolute_schmidtK_purity_ball SchmidtCollar.strict_schmidt_radius SchmidtCollar.strict_absolute_schmidt_purity propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
  LEAN_PATH="$out/challenge:$deps" leanexport Challenge -- "${targets[@]}" > "$out/challenge.ndjson"
  LEAN_PATH="$out:$deps" leanexport Solution -- "${targets[@]}" > "$out/solution.ndjson"
  lake comparator --config comparator.json --challenge-from-export "$out/challenge.ndjson" --solution-from-export "$out/solution.ndjson"
fi
