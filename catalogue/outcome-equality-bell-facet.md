# Faleiro–Hirsch–Zambrini Cruzeiro–Gisin outcome-equality Bell facet conjecture: counterexample

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** A single explicit ten-input, four-output bipartite equality-only Bell inequality is a facet of both the projected local polytope (dimension 100, tight face 99) and the ordinary full local polytope (dimension 960, tight face 959). Its attained maxima are L=5, Q=NS=S=6, refuting the universal strict quantum-to-no-signalling gap. The quantum witness is an actual normalized two-ququart projective strategy. The graph-coloring gadget and quaternion strategy are prior work; this is not a solution of Gill’s separate question.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`daf2b180970173e11e36ebd1ae2feb3169833804`](https://github.com/n1stal/conjecture-lab/tree/daf2b180970173e11e36ebd1ae2feb3169833804)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/daf2b180970173e11e36ebd1ae2feb3169833804/PalomarPackages/OutcomeEquality/Solution.lean)
- [Paper (PDF)](../papers/outcome-equality-bell-facet/paper.pdf) · [LaTeX source](../papers/outcome-equality-bell-facet/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/daf2b180970173e11e36ebd1ae2feb3169833804/PalomarPackages/OutcomeEquality/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47035410776)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000066&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47100570234)

## Original source and attribution
- [Unnumbered bipartite facet conjecture following equation (8) and no-signalling saturation](https://arxiv.org/html/2603.17030v2)

## Statement and platform acknowledgements
- [Ricardo Faleiro, Flavien Hirsch, Emmanuel Zambrini Cruzeiro and Nicolas Gisin](https://arxiv.org/html/2603.17030v2) — Original conjecture. Outcome-equality projection and strict quantum-to-no-signalling hierarchy.
- [Laura Mančinska and David E. Roberson](https://arxiv.org/abs/1801.03542) — Prior quantum-coloring graph. G14 coloring separation; not a new graph or coloring strategy.
- [Cameron, Montanaro, Newman, Severini and Winter](https://arxiv.org/abs/quant-ph/0608016) — Prior quaternion construction. Orthogonal representation to quantum coloring.
- [Gisin, Méthot and Scarani](https://arxiv.org/abs/quant-ph/0610175) — Prior ordinary perfect Bell facet. Magic Square tests are not raw full-output equality tests; no general first perfect-facet claim.

## Related proofs of the same original problem
- [Combined problem record](problems/outcome-equality-facet-group.md)

## External citations received
- [A Bell facet reaches the no-signalling bound with a quantum strategy, AI Proof Watch assessment](https://aiproofwatch.com/updates/a-bell-facet-reaches-the-no-signalling-bound-with-a-quantum-strategy-f8455a7e) (verified 2026-12-20). The source-based assessment cites the versioned Palomar entry and links the pinned proof materials. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000066&version=1).

## Lean declarations

- `OutcomeEquality.fhzg_strict_gap_counterexample`

## Cite this result

```bibtex
@misc{nistal2026outcomeequalitybellfacet,
  author = {Nistal, Jaime},
  title = {{Faleiro–Hirsch–Zambrini Cruzeiro–Gisin outcome-equality Bell facet conjecture: counterexample}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000066&version=1},
  note = {Conjecture Lab, source commit daf2b180970173e11e36ebd1ae2feb3169833804; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
