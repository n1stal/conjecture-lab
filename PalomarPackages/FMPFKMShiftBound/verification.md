# Verification

- Toolchain: leanprover/lean4:v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Fresh directory replay compiled all 8 supports and Solution with `-DwarningAsError=true`; no errors and no warnings. Challenge alone used exactly its two intended statement placeholders.
- Both selected theorem axioms outputs: `[propext, Classical.choice, Quot.sound]`.
- Raw AST comparison of the structure, constructor, all structure projections, 7 model definitions, and both selected theorem types: byte-identical 115,975 bytes, SHA256 c5f7bfaa3b7153f266f2383025716197d6e2aae1b9dd1a8fad255bc973e62da7.
- The proof uses actual order-map cardinalities at every natural t and derives the negative-integer root through ideal inversion; no imported source conjecture or external reciprocity assumption is used. Source-equivalence module verifies adjacent decreasing fillings.
- No human peer review or claim of a solution to the larger corrected-shift conjecture.
