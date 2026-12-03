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
mkdir -p "$out/proof" "$out/challenge"
export LEAN_PATH="$out/proof:$deps"
echo "Lean: $("$bin" --version)"
while IFS= read -r f; do
  echo "Checking $f"
  mkdir -p "$(dirname "$out/proof/$f")"
  "$bin" -j 1 -DwarningAsError=true -o "$out/proof/${f%.lean}.olean" "$f" 2>&1 |tee "$out/current.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|warning:|^error' "$out/current.log"; then exit 1; fi
done < BUILD_ORDER.txt
echo "Checking Solution.lean"
"$bin" -j 1 -DwarningAsError=true -o "$out/proof/Solution.olean" Solution.lean 2>&1 |tee "$out/current.log"
python3 - "$out/current.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
assert not re.search(r'sorryAx|Lean.ofReduceBool|warning:|^error',s,re.M),s
names=['clarisse_schmidt_two_white_noise','clarisse_sharpness','one_copy_distillability_strict','one_copy_equality_counterexample','absolute_SN2_of_spectral_threshold','abms_conjecture_one_chi_two','clarisse_sharpness_each_dim']
for name in names:
    m=re.search(r"'ClarisseK2\."+name+r"' depends on axioms: \[([^]]*)\]",s)
    assert m and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'},name
PY
echo "PASS: all 114 proof/interface modules and Solution, seven principal endpoints standard three axioms."
LEAN_PATH="$deps" "$bin" -j 1 -o "$out/challenge/Challenge.olean" Challenge.lean 2>&1 |tee "$out/challenge.log"
python3 - "$out/challenge.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
assert s.count("warning: declaration uses "+chr(96)+"sorry"+chr(96))==7 and 'error:' not in s
PY
echo "PASS independent Challenge (seven intended theorem placeholders)"
if [[ ${CHECK_COMPARATOR:-0} == 1 ]]; then
  export PATH="$(dirname "$bin"):$PATH"
  targets=(Quot Quot.mk Quot.lift Quot.ind ClarisseK2.clarisse_schmidt_two_white_noise ClarisseK2.clarisse_sharpness ClarisseK2.one_copy_distillability_strict ClarisseK2.one_copy_equality_counterexample ClarisseK2.absolute_SN2_of_spectral_threshold ClarisseK2.abms_conjecture_one_chi_two ClarisseK2.clarisse_sharpness_each_dim propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
  LEAN_PATH="$out/challenge:$deps" leanexport Challenge -- "${targets[@]}" > "$out/challenge.ndjson"
  LEAN_PATH="$out/proof:$deps" leanexport Solution -- "${targets[@]}" > "$out/solution.ndjson"
  lake comparator --config comparator.json --challenge-from-export "$out/challenge.ndjson" --solution-from-export "$out/solution.ndjson"
fi

