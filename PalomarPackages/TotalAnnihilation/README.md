# The total domination–annihilation conjecture

Jaime Nistal, with OpenAI Codex-assisted mathematical research and
formalization (December 2, 2026).

For every finite connected simple graph with at least two vertices,
let γ_t denote its total domination number and a its annihilation
number (the largest size of a vertex subset whose sum of degrees
is at most the edge count). We prove **γ_t ≤ a+1**, resolving
Desormeaux–Haynes–Henning's Question 1 from 2013. We also prove
Graffiti.pc Conjectures 298 and 299: for every connected simple graph of
order at least three, **γ_t ≤ a + χ_C4** and **γ_t ≤ a + n₂**, where
χ_C4 is zero if the graph contains any four-cycle and one otherwise,
and n₂ is its number of degree-two vertices.

See PROOF.md for the complete mathematical argument, PRIOR_ART.md for
source and literature checks, and MIXED-HYPERGRAPH.md for the elementary
weighted transversal prerequisite. See GRAFFITI298-PROOF.md for
the full companion four-cycle strengthening.

## Formalization

- Lean 4.36.0 (lean-toolchain).
- Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Exact selected declarations are
  `TotalAnnihilation.desormeaux_haynes_henning_conjecture`,
  `TotalAnnihilation.graffiti299_simple`, and
  `TotalAnnihilation.graffiti298_simple`, exported by Solution.lean.
- All three theorem statements use Mathlib SimpleGraph, finite vertex sets,
  actual degree/cardinality and its standard Connected property.
  The selected proofs use only the standard Lean axioms propext,
  Classical.choice, Quot.sound. No unproved geometric/combinatorial
  assumptions, numerical testing, or native oracle are present.
- Challenge.lean imports Mathlib only and has three intentional theorem
  placeholders. The solution and its imports never import Challenge.
- 31 mathematical modules and one Solution wrapper build strictly.
  No workspace-local proof artifacts or additional Mathlib modules
  are required.

To build via Lake, use `lake build Solution`. For the fresh isolated
source replay, `python3 verify.py`. See VERIFICATION.md. The local
export comparator passed definition and axiom gates but the final
export-check subprocess was blocked by the local sandbox runtime;
a hosted official check is needed. No human-review claim is made.

License Apache-2.0; see LICENSE.

A supplementary stronger theorem, `TotalAnnihilation.simple_multiple_cycle_bound`, proves the uncorrected bound γ_t ≤ a for any connected finite simple graph containing a simple cycle of length divisible by four. It is also strictly verified, but is not treated as an additional original conjecture or selected registry statement.
