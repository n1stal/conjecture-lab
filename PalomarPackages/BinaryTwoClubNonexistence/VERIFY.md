# Mechanical verification receipt

- Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All 20 source modules in MODULES compile with warnings as errors.
- `#print axioms BinaryTwoClub.no_binary_two_club`: propext, Classical.choice, Quot.sound only.
- Standalone Challenge imports Mathlib only and has exactly one intentional sorry. No sorry/admit/native_decide in proof files.
- Canonical raw declaration audit of IsTwoClub type and value and selected theorem type is byte-identical between Solution and Challenge. SHA256 d23dca263d5da274b05a29c7049b4fbeafb4eb25dd9d4fa3bd53b7ec9bef7540.
- To reproduce with pinned Mathlib: `lake update`, `lake exe cache get`, `./verify.sh`. Challenge is separately compiled by protected verifier.
- Independent source-only replay passed all 20 reachable proof modules, followed by canonical binder normalization and rechecking six affected modules plus standalone Challenge. Exact sources match the audited copies byte-for-byte. Receipts INITIAL-REPLAY.log, FINAL-REPLAY.log, CANONICAL-SUFFIX.log, CHALLENGE.log and SOURCE_SHA256SUMS included.
