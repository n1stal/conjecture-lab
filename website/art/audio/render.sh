#!/usr/bin/env bash
# First Light. Use local build, dependency, and temporary directories.
set -euo pipefail
cd "$(dirname "$0")"
export HOME="$PWD" XDG_CACHE_HOME="$PWD/.cache" TMPDIR="$PWD/.tmp"
export PYTHONPYCACHEPREFIX="$PWD/.pycache" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$TMPDIR" "$XDG_CACHE_HOME"
if [[ ! -x .venv/bin/python ]]; then
    python3 -m venv .venv
fi
.venv/bin/python -m pip --disable-pip-version-check install -q -r requirements.txt
.venv/bin/python score.py --out .tmp/master.wav
.venv/bin/python verify.py .tmp/master.wav
mv .tmp/master.wav score.wav
