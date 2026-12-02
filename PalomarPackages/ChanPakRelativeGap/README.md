# Chan–Pak unrestricted relative linear-extension bound: a sharp negative answer

For every positive integer c, the smallest finite poset that realizes the ratio (c+1)/c between its number of linear extensions and the number after deleting one point has exactly c+1 vertices. This disproves the unrestricted size-bound question of Chan–Pak (2024), §1.5, while leaving Ghodsi's fixed-gap theorem intact.

- PROOF.md gives the written proof, original sources, and novelty scope.
- Challenge.lean states both selected theorems using literal linear-extension counts.
- Solution.lean imports the complete kernel-checked derivation.
- Verification: Lean 4.36.0 and pinned Mathlib, warning-free solutions. No custom axioms.
