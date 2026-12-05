# Analytic-complete attainable sets for signed Cesàro-summable series

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Both questions in Erdős–Hanani Problem 5 have negative answers: every signed C₁-attainable set is analytic, but one is analytic-complete under continuous reductions of analytic subsets of Baire space and hence non-Borel. Another has attainable set exactly ℝ∖(2ℤ+1), open and dense and nonmeager near every point of (0,2) without containing (0,2). No rearrangement is allowed; this is sign choice in the given order. The individual ranks of Borel attainable sets are not classified.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hanani-1962-problem5/source/EH1962P5Final.lean)
- [Paper (PDF)](../papers/erdos-hanani-1962-problem5/paper.pdf) · [LaTeX source](../papers/erdos-hanani-1962-problem5/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hanani-1962-problem5/STATEMENTS.md)

## Original source and attribution
- [Erdős–Hanani, On C₁-summability of series (1962), Problem 5, printed p.12.](https://www.renyi.hu/~p_erdos/1962-11.pdf)

## Statement and platform acknowledgements
- [Paul Erdős](https://www.renyi.hu/~p_erdos/1962-11.pdf) — problem proposer. Joint Problem 5 with Haim Hanani.
- [Haim Hanani](https://www.renyi.hu/~p_erdos/1962-11.pdf) — problem proposer. Joint Problem 5 with Paul Erdős.

## Lean declarations

- `ErdosHanani1962.exists_attainable_open_dense_not_all_interval`
- `ErdosHanani1962.erdos_hanani_1962_problem5_category_negative`
- `ErdosHanani1962.illFounded_not_measurable`
- `ErdosHanani1962.attainable_analytic`
- `ErdosHanani1962.erdos_hanani_1962_problem5_nonBorel`
- `ErdosHanani1962.erdos_hanani_1962_problem5_analytic_complete`
- `ErdosHanani1962.erdos_hanani_1962_problem5`

## Cite this result

```bibtex
@misc{nistal2026erdoshanani1962problem5,
  author = {Nistal, Jaime},
  title = {{Analytic-complete attainable sets for signed Cesàro-summable series}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
