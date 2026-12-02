# Kurz's mixed-dimensional divisible code conjecture

**Result:** full proof of Remark B.1 of Sascha Kurz's [Divisible additive codes](https://arxiv.org/html/2611.41770v1#A2.SS2), with complete Lean verification.

For a finite field of characteristic p and order q, h≥2, and Δ any nonnegative power of p, a Δ-divisible mixed-dimensional projective h-system of length n≥1 exists precisely when n mod Δ=0 or n>q(n mod Δ).

- [Written proof](PROOF.md)
- [Lean solution](Solution.lean)
- [Exact challenge statement](Challenge.lean)

Lean 4.36.0 and pinned Mathlib. Run `lake build Solution`. The selected theorem is `KurzLengths.characteristic_power_hyperplane_characterization`; its axiom audit uses only propext, Classical.choice, Quot.sound. Challenge.lean contains the single intentional comparator sorry; Solution.lean has none.

The proof credits Kurz for the existing necessity argument and constructions. The new semigroup argument closes the general parameter gap. No independent human peer review or source-author endorsement is claimed. Research directed by Jaime Nistal, with OpenAI Codex AI coauthor/contributor.
