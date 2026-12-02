#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build Solution
while IFS= read -r module; do
  lake env lean -DwarningAsError=true "$module.lean"
done < MODULES
lake build Challenge
lake env lean -DwarningAsError=true RawChallengeAudit.lean > raw-challenge.log
lake env lean -DwarningAsError=true RawSolutionAudit.lean > raw-solution.log
sed 's/RawChallengeAudit/RawAudit/g' raw-challenge.log > raw-challenge.normalized
sed 's/RawSolutionAudit/RawAudit/g' raw-solution.log > raw-solution.normalized
cmp raw-challenge.normalized raw-solution.normalized
sha256sum raw-challenge.normalized raw-solution.normalized
