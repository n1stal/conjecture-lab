# A universal abundance bound above 0.385000001 for union-closed families

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Every finite nontrivial union-closed family of finite sets over an arbitrary ground type has an element of frequency strictly greater than 0.385000001. The universal infimum is at least 0.385000001. The full half-frequency conjecture remains open. All actual kernel checks and final theorem passed in a staged replay; a second completely cold whole-source Lean replay is not claimed. Historical improvement over the preceding reported bound. On 4 December 2026, Asaka Astronage reported a stronger family-wise Lean bound >0.3850905 (Hexagon 2612.00374v1); this result is not the current strongest announced bound.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`41e7993bcdf6a664f09479dd6ba3e03b129118b0`](https://github.com/n1stal/conjecture-lab/tree/41e7993bcdf6a664f09479dd6ba3e03b129118b0)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/41e7993bcdf6a664f09479dd6ba3e03b129118b0/research/frankl-bound-385/lean/RecoveredFinal385.lean)
- [Paper (PDF)](../papers/frankl-bound-385/paper.pdf) · [LaTeX source](../papers/frankl-bound-385/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/41e7993bcdf6a664f09479dd6ba3e03b129118b0/research/frankl-bound-385/README.md)

## Original source and attribution
- [Peng, December 3, 2026: preceding announced ordinary-uniform bound 0.3845212599668](https://hexagonmath.org/2612.00255v1)

## Statement and platform acknowledgements
- [Xuyang Peng](https://hexagonmath.org/2612.00255v1) — Preceding strongest announced bound and source techniques. Previous ordinary-uniform announced bound 0.3845212599668; detailed entropy-source credits in the paper.
- [Frankl union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture) — Original open problem. The present theorem is an improved lower bound, not the half-frequency conjecture.
- [Asaka Astronage](https://hexagonmath.org/2612.00374v1) — Later stronger reported bound. Published 4 December 2026, reports Lean-verified family-wise >0.3850905. Later work, not a premise or source of our earlier proof.

## Lean declarations

- `FranklRecovery.Final.union_closed_frequency_gt_385`

## Cite this result

```bibtex
@misc{nistal2026franklbound385,
  author = {Nistal, Jaime},
  title = {{A universal abundance bound above 0.385000001 for union-closed families}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/41e7993bcdf6a664f09479dd6ba3e03b129118b0},
  note = {Conjecture Lab, source commit 41e7993bcdf6a664f09479dd6ba3e03b129118b0; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
