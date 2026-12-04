# Finite versus finite-expected resources for exact bipartite nonlocal simulation

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Every finite real bipartite nonsignalling table has an exact ordinary binary PR simulation with synchronized almost-sure termination, finite expected calls and polynomial common-denominator approximation cost. Conversely every fixed finite family of independent finite-alphabet nonsignalling resource boxes has an actual finite maximally entangled quantum experiment whose exact simulation is impossible for any budget preselected independently of resource outputs, including arbitrary ordinary seed mixtures. Explicit six-dimensional, sixteen-setting PR obstruction. Literal complex PVMs, actual raw adaptive product law, rational decomposition and stopping probabilities verified in 17 fresh Lean modules, standard axioms only. No physical signaling or multipartite claim. Grouped companions: exact randomized common fixed definite-order modular conversion iff target modulus divides a finite prefix capacity product (fresh 12 modules); exact optimal all-d expected binary PR cost E_d=∑(2^n mod d)/2^n attained by one-sided adaptive local order (fresh 10 modules, physical lower projection justified in the paper). Both separately audited; precise order notions distinguished. Three linked manuscripts, not three independent original-conjecture counts. Expanded common-order proof: literal finite arbitrary crossed/adaptive labeled trees yield exact denominator and average TV lower bound; actual three-PR output-dependent order gives synchronized exact mod-3 simulation, success 3/4 and mean four calls, answering the separate 2022 three-box question. Fresh 16-module replay includes unchanged 12 prior modules. Full homogeneous fixed-common-order uniform permutation-box classification: exact almost-sure simulation with arbitrary ordinary tapes iff the normalized monodromy group G is solvable and |G| divides a power of q, equivalently bounded finite common-order simulation. Actual same stable paired-digit local protocol model, 22 fresh strict modules and two independent raw audits. No heterogeneous-resource, dynamic-order or general NS coarse-graining claim. Crossed finite adaptive local orders: every q-smooth finite abelian affine uniform permutation table and every table with q-smooth monodromy order is exactly realizable, without solvability. For arbitrary two-setting permutation tables with binary PR resources, finite exact realizability is equivalent to the gcd of actual normalized monodromy cycle lengths being a power of two, including necessity for arbitrary ordinary seeds selecting preselected finite budgets. Full joint law, fresh 47-module strict replay and two independent literal audits. No all-multiple-input crossed classification or history-dependent unbounded-stopping necessity.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`3d633adc31b38fbcb96800b781c0f9d973518d7f`](https://github.com/n1stal/conjecture-lab/tree/3d633adc31b38fbcb96800b781c0f9d973518d7f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/3d633adc31b38fbcb96800b781c0f9d973518d7f/research/nonlocality-finiteness-dichotomy/lean/ExpectedSolution.lean)
- [Paper (PDF)](../papers/nonlocality-finiteness-dichotomy/paper.pdf) · [LaTeX source](../papers/nonlocality-finiteness-dichotomy/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/3d633adc31b38fbcb96800b781c0f9d973518d7f/research/nonlocality-finiteness-dichotomy/COMPANIONS.md)

## Original source and attribution
- [Forster–Wolf (2011) §III.C after Theorem 2 explicit denominator efficiency question; prior finite-budget nonuniversality and orthogonal-context geometry credited](https://arxiv.org/abs/0808.0651v4)

## Statement and platform acknowledgements
- [Forster–Wolf](https://arxiv.org/abs/0808.0651v4) — Original approximate universality and resource-efficiency question. 2011 theorem 2 and explicit open question; prior rational permutation lift credited.
- [Harding–Jager–Smith](https://doi.org/10.1007/s10773-005-3981-x) — Prior orthogonal-context geometry. 2005 Lemma 1; the context construction itself is not new.
- [Dupuis–Gisin–Hassidim–Méthot–Pilpel](https://arxiv.org/abs/quant-ph/0701142v2) — Prior finite-type marginal-ring obstruction. Prior general nonsignalling obstruction; physical quantum specialization distinguished.
- [Graham–Hoza](https://doi.org/10.1103/PhysRevLett.119.050402) — Prior quantum-resource nonuniversality. Prior universal Bell correlation results credited.
- [Bodor–Kálmán–Koniorczyk](https://arxiv.org/abs/2201.09554) — Prior exact binary-input shift-box interconversion. 2022 error-free interconversion and synchronized stopping context credited.
- [L. Ciardo](https://arxiv.org/abs/2609.14632v1) — Prior context design in quantum linear equations. Recent use of context design in quantum CSP, distinct from resource simulation question.
- [D. E. Knuth and A. C. Yao](https://pascal-francis.inist.fr/vibad/index.php?action=getRecordDetail&idt=PASCAL7730279465) — Prior classical optimum fair-bit sampling cost. The classical cost formula is prior, the new theorem attains it under the nonlocal support constraint.
- [Jérémie Lumbroso](https://arxiv.org/abs/1304.1916) — Prior classical fast dice roller. Optimal uniform sampling credited.

## Earlier verified versions
- Original finite-versus-finite-expected proof and manuscript: [proof](https://github.com/n1stal/conjecture-lab/blob/011dd5c1a80fefec616bb70de4d016cfa6b2589b/research/nonlocality-finiteness-dichotomy/PROOF.md)
- Grouped original dichotomy with initial common-order and optimal modular proof: [proof](https://github.com/n1stal/conjecture-lab/blob/7753ffa03a4a9cedd3d62d089a2f447e71c13da3/research/nonlocality-finiteness-dichotomy/COMPANIONS.md)
- Previous grouped exact finite/expected and expanded crossed modular proof: [proof](https://github.com/n1stal/conjecture-lab/blob/f685cddbf8050870f6431e2852c7866a24505e1a/research/nonlocality-finiteness-dichotomy/COMPANIONS.md)
- Previous exact homogeneous fixed common-order monodromy classification: [proof](https://github.com/n1stal/conjecture-lab/blob/8537daa8294bdd33fc7ee66dab4e1260f5987253/research/nonlocality-finiteness-dichotomy/COMPANIONS.md) · [paper](https://github.com/n1stal/conjecture-lab/blob/8537daa8294bdd33fc7ee66dab4e1260f5987253/papers/nonlocality-finiteness-dichotomy/monodromy-common-order/paper.pdf)
- Independent hosted mechanical comparison of the original 17-module dichotomy only, not later companions: [proof](https://github.com/n1stal/conjecture-lab/blob/208475b1cfcf78936504d55e615f87e05fa6c63b/PalomarPackages/NonlocalityFiniteness/PORT-STATUS.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47265225168)

## Lean declarations

- `SimplexQuantum.no_finite_quantum_unit`
- `SimplexQuantum.FixedObstruction.no_ordinary_seed`
- `ExpectedPR.exact_finite_expected_universality`
- `ExpectedPR.protocol_at_denominator`
- `SameOrderBox.probability_tapes_same_order_exact_iff`
- `OptimalModPR.optimal_exact_modular_conversion`
- `OptimalModPR.ordinary_seed_expected_lower_at_input`
- `CommonMonodromy.raw_common_order_exact_iff`
- `CommonMonodromy.raw_common_order_bounded_iff`
- `CrossedAffine.affine_finite_crossed`
- `CrossedAffine.smooth_group_crossed`
- `FixedPermutation.finite_two_input_exact_iff`
- `FixedPermutation.arbitrary_seed_finite_necessary`
- `FixedPermutation.exact_arbitrary_seed_requires_dyadic_gcd`

## Cite this result

```bibtex
@misc{nistal2026nonlocalityfinitenessdichotomy,
  author = {Nistal, Jaime},
  title = {{Finite versus finite-expected resources for exact bipartite nonlocal simulation}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/3d633adc31b38fbcb96800b781c0f9d973518d7f},
  note = {Conjecture Lab, source commit 3d633adc31b38fbcb96800b781c0f9d973518d7f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
