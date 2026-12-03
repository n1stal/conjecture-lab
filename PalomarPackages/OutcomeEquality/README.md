# An outcome-equality Bell facet attaining the no-signalling bound

**Jaime Nistal · 3 December 2026**  
Research assistance, formalization and checks: OpenAI Codex.

[Paper (PDF)](paper.pdf) · [Mathematical proof (Markdown)](PROOF.md) · [LaTeX source](paper.tex) · [Independent Lean statement](Challenge.lean) · [Lean solution](Solution.lean)

In a game with 42 possible tests, separated classical players with shared randomness pass at most 41 of them on average under uniform testing; two entangled four-dimensional systems pass all 42. Every test asks only whether the players' two four-valued answers are equal or different. What matters here is that the classical inequality defines a **facet** even after discarding everything except these equality probabilities.

For the signed functional in the paper, the exact maxima are **local 5; quantum, no-signalling and unrestricted signalling 6**. The facet has dimension 99 in the 100-dimensional equality projection, and its pullback has dimension 959 in the ordinary 960-dimensional local Bell polytope.

This is a counterexample to the strict quantum-to-no-signalling clause conjectured by [Faleiro, Hirsch, Zambrini Cruzeiro and Gisin](https://arxiv.org/html/2603.17030v2) after Eq. (8). The number of reported outputs is fixed at four on each side, as in their fixed-outcome scenarios. The example *does* have a quantum advantage. It does not answer Gill's separate question about whether every ordinary nontrivial facet has such an advantage, nor claim a first perfect quantum game or a first ordinary perfect facet.

## Check without Lean

From this directory, using only Python 3's standard library:

```sh
python3 verify.py
python3 verify_full.py
```

The first script checks the four-color obstruction, 100 tight augmented equality rows of rank 100 modulo 1009, and the normalized rational Born probabilities. The second confirms all [960 listed deterministic strategies](full-facet-960.txt) score five and their full, raw 1,600-coordinate joint probability tables are linearly independent modulo two. The paper explains why these finite certificates prove the stated real affine dimensions for the full convex hull, not merely a sampled subpolytope.

## Replay the exact theorem

Toolchain: Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan, git and Lake installed:

```sh
lake exe cache get
lake build Challenge Solution
lake env bash replay.sh
lake comparator --config=comparator.json
```

`replay.sh` compiles every solution dependency from fresh **project** objects with warnings treated as errors. The only intentional `sorry` is the challenge declaration, which is not imported by the solution. The public endpoint is `OutcomeEquality.fhzg_strict_gap_counterexample`. It proves the actual convex-hull dimensions, exact projection of the exposed face, the four attained maxima and the explicit normalized four-by-four complex Born realization. Its axiom report is exactly `propext`, `Classical.choice`, `Quot.sound`. For broader physical models including mixed states and general POVMs, the same exact optimum follows because they include the explicit strategy and cannot exceed the proved unrestricted normalized bound.

See [verification and local preflight status](VERIFICATION.md), [strict replay](strict-replay.log), [ordinary-facet audit](OrdinaryAudit.md), and [formalization metadata](formalization.yaml).

## Source map

| Modules | Role |
|---|---|
| [PublicModel](PublicModel.lean), [Challenge](Challenge.lean), [Solution](Solution.lean) | Mathematical objects, independent challenge and solved comparison endpoint. |
| [SmellsCore](SmellsCore.lean) | Signed functional, coloring obstruction and distributional upper bound. |
| [FacetElim](FacetElim.lean), [FacetData](FacetData.lean), [FacetGeometry](FacetGeometry.lean) | A separate Lean proof of projected facetness by 99 forced coefficient comparisons. |
| [QuantumReal](QuantumReal.lean), [QuantumInstance](QuantumInstance.lean), [QuantumComplex](QuantumComplex.lean), [QuantumUnrestricted](QuantumUnrestricted.lean), [Result](Result.lean) | Local bases, complex physical state, Born probabilities, normalization and attained optima. |
| [BellTrees](BellTrees.lean), [BellTreeRunner](BellTreeRunner.lean), [BellAlgebra](BellAlgebra.lean), [BellCertificate](BellCertificate.lean), [OrdinaryBounds](OrdinaryBounds.lean), [OrdinaryFacet](OrdinaryFacet.lean), [FullResult](FullResult.lean) | Full-probability certificates, polytope and tight-face projection bridge. |

The [paper's prior-work section](PROOF.md#attribution-and-scope) distinguishes this facet construction from [Yu–Oh's rays](https://arxiv.org/abs/1109.4396), [Mančinska–Roberson's coloring gap](https://arxiv.org/abs/1801.03542), the [Cameron–Montanaro–Newman–Severini–Winter quaternion construction](https://arxiv.org/abs/quant-ph/0608016), and the earlier [Gisin–Méthot–Scarani ordinary Magic Square facet](https://arxiv.org/abs/quant-ph/0610175).
