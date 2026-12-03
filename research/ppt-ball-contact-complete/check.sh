#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${HLAB_MATHLIB_LEAN_PATH:-}" ]]; then
  export HLAB_MATHLIB_LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export HLAB_LEAN_BIN="$(lake env which lean)"
fi
exec bash "$PWD/replay-private-or-lake.sh"
