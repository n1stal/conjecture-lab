# Mechanical verification

- Lean 4.36.0, exact pinned Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All 12 mathematical source modules were compiled from source with warnings treated as errors in a new directory, using no original solution olean path. CLEAN_REPLAY.log records each pass.
- The standalone Challenge was compiled with only the Mathlib dependency paths, with exactly two intentional theorem-placeholder warnings and no access to the solution.
- Separate raw expression audits of the two environments matched byte-for-byte for all four source-model definitions and the two selected theorem types. The canonical output is RAW_AST.txt; audit drivers are RawChallengeAudit.lean and RawSolutionAudit.lean.
- A second independent source-only replay of the 9 core mathematical modules reported all passes and standard axioms only.
- The selected theorems depend only on propext, Classical.choice, Quot.sound. No solution placeholder, custom axiom or native_decide appears.
- These are local strict Lean replays. **No hosted Palomar verification or human editorial approval is claimed in this package.**

Reproduce with pinned Mathlib via `./verify.sh`; build the independent Challenge separately. `LEAN_SOURCE_SHA256SUMS` pins exact checked source files. The Challenge's two intentional sorry placeholders are not imported by Solution.

Canonical raw AST SHA256: 85e315e256ddd6c243b1e3b58d3192842d3a8100f1e967b6eecef156730321c4
Canonical replay log SHA256: e655dda2ee096b517ba4218add1f0bd272d02c5bdf92edb2a62b2fc52ca3ac1d
Standalone Challenge SHA256: ed38da98e45aba851e3037132c959857dbd24ce3f4b310b36bc961a730b9164a
Independent core source-manifest SHA256: 966cfefe9924b5e9065686ac84d8d9d06d6f2ffb9b10e1ce117db889517bee17
Independent core replay-log SHA256: 11c43ca52a8a0b119f98dab21517caeb567b5a8c5d1487265b630daefafda817
