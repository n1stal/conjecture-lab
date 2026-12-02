#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build Solution
while IFS= read -r module; do
  lake env lean -DwarningAsError=true "$module.lean"
done < MODULES
