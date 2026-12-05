#!/usr/bin/env bash
# Rebuild all exact project sources into an initially empty directory.
# This Linux guarded replay requires pinned dependency objects already available.
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$ROOT"
sha256sum -c SOURCE-SHA256SUMS.txt
if [ -z "$(printenv LEAN || true)" ]; then export LEAN="$(elan which lean)"; fi
"$LEAN" --version
if [ -z "$(printenv MATHLIB_LEAN_PATH || true)" ]; then
  P="$ROOT/.lake/packages"
  [ -d "$P/mathlib/.lake/build/lib/lean" ] ||
    { echo "Run lake update and lake exe cache get with the pinned lakefile first."; exit 1; }
  test "$(git -C "$P/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  export MATHLIB_LEAN_PATH=$(printf '%s:' "$P"/*/.lake/build/lib/lean | sed 's/:$//')
fi
WORK=$(mktemp -d /tmp/erdos539-fresh.XXXXXXXX)
cp "$ROOT"/*.lean "$ROOT"/SOURCE-ORDER.txt "$ROOT"/check-one.py "$ROOT"/check-all.py "$WORK/"
cd "$WORK"
unset SHARP_OBJECTS SHARP_LOGS LEAN_PATH
python3 check-all.py | tee replay.log
python3 - <<'PY'
from pathlib import Path
import hashlib
r=Path('.')
mods=r.joinpath('SOURCE-ORDER.txt').read_text().split()
assert len(mods)==13
for m in mods:
    h=hashlib.sha256(r.joinpath(m+'.lean').read_bytes()).hexdigest()
    assert r.joinpath('logs',m+'.good-sha').read_text().strip()==h
    log=r.joinpath('logs',m+'.log').read_text()
    assert 'END code=0' in log and 'guard=OK' in log
    assert 'sorryAx' not in log
end=r.joinpath('logs','SharpSolution.log').read_text()
for name in ['finite_log_growth','small_projection','positive_cofactor_log','erdos539_sqrtlog_lower']:
    assert f"'Erdos539Sharp.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in end
print('FRESH ALL 13 STRICT; standard axioms only')
PY
echo "Replay receipts: $WORK"
