#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
# Compile only solution modules strictly. The protected Challenge intentionally contains a sorry.
lake build DecisionBridge
