# Local mechanical verification

Verified December 2, 2026 with Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Every source module compiled in clean dependency order, including the independently compiled Challenge. All solution modules use the public module syntax. Only the two Challenge theorem bodies are admitted intentionally. No solution file contains an admitted proof, native_decide, or a new axiom declaration.

Selected theorems report:

- Mizzi.mizzi_cousins_conjecture depends on axioms: [propext, Classical.choice, Quot.sound]
- Mizzi.mizzi_unstable_conjecture depends on axioms: [propext, Classical.choice, Quot.sound]

Raw Lean AST outputs of all twelve model definitions (types and values) and both selected theorem types were independently compared byte-for-byte after stripping just the diagnostic source filename and position prefixes. The outputs are identical (131306 bytes each), SHA-256 d860eff3f907af635e970d3b0645f800b364dc07d1c79ae776330038dbf2b149.

The literal cover statements have the original paper's standing connected non-bipartite hypotheses. The underlying TF formulations are proved without those hypotheses. This verification does not represent human peer review, author endorsement, or publication in Palomar.
