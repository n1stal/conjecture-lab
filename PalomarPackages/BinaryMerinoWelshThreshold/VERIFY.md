# Mechanical verification receipt

- Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All 17 source modules in MODULES strictly compiled with warnings as errors. Independent clean replay used no original local olean files, and passed all 17. CORE_AUDIT.log / FINAL_AUDIT.log give results.
- `#print axioms BinaryMW.binary_merino_welsh_sharp_lower`: propext, Classical.choice, Quot.sound only.
- Independent standalone Challenge imports Mathlib only, and its sole intentional sorry is the selected theorem placeholder. Solution and model contain no sorry/admit/native_decide.
- Canonical exact raw declaration audit of F, binaryRep, admissible, tutte and selected theorem type is byte-identical between Solution and Challenge. RawChallengeAudit.txt and RawSolutionAudit.txt SHA-256: `33946d35836c4c82787042ee074003798bce6e79cfc228f60269aecba9f7fcb4`.
- To reproduce with pinned Mathlib: `lake update`, `lake exe cache get`, `./verify.sh` (the selected Solution imports all relevant dependencies). Challenge is intentionally separate and compiled by Palomar's protected verifier.
- The prior general sharp upper theorem is not machine checked here and has not been claimed as new.
