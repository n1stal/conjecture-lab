# Accumulation laws for normalized Ehrhart vectors

**Jaime Nistal**, with research and formalization by OpenAI Codex. December 2, 2026.

We give an exact geometric characterization and a construction for [Braun, Hlavacek, Meza, Morales and Vindas-Meléndez, Question 5.3](https://arxiv.org/html/2607.15886v1#S5). These are probability distributions formed from lattice-point counts in dilates of polytopes. Even when the dimension is fixed, many different limits occur.

For every fixed dimension at least two, a vector is an accumulation point **if and only if** its entries are the normalized finite differences of the volumes of integer-indexed slices of one finite-layer convex body. The limit model retains integer coordinates in some directions and turns the others into ordinary volume. It has at least one continuous direction. For every model, rounding its stretched fibres gives actual lattice polytopes whose distributions converge to that vector.

**Version 2 also gives a finite-data closure characterization:** the entire accumulation set is exactly the closure of the laws computed from finite integer vertex sets in d−1 discrete coordinates and a single continuous interval coordinate. This is a countably parametrized family; it does not assert that every point is itself one such law. See [the supplementary proof](INTERVAL_CLOSURE.md).

This is not just the Eulerian limit for dilates of one polytope, nor a finite-dimensional search over small examples. It is also **not** a finite system of inequalities, a uniqueness result, or a numerical membership algorithm.

- [Full theorem, proof and worked two-dimensional illustration](PROOF.md)
- [Standalone formal statement](Challenge.lean) · [selected proved theorems](Solution.lean) · [implementation and theorem map](VERIFY.md)
- [Original question, prior results and scope](PRIOR_ART.md)

No human peer review or endorsement by the source authors is claimed.
