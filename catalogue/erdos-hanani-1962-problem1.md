# The sharp forward-mass coefficient in Erdős–Hanani's 1962 Problem 1

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The least coefficient in the forward-mass condition is exactly 2: if for every η>0 and every sufficiently large n the next floor(η n/a_n) terms have sum greater than C a_n+η, then C≥2 suffices for all real numbers to be signed C₁-attainable. Every C<2 admits a strictly positive divergent sequence satisfying the condition with no finite C₁-attainable point. Includes the original coefficient 1, small constant improvements, and a variable-small improvement. Sufficiency at 2 is the original authors' Theorem 2; the counterexamples establish matching necessity.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hanani-1962-problem1/source/EH1962P1Final.lean)
- [Paper (PDF)](../papers/erdos-hanani-1962-problem1/paper.pdf) · [LaTeX source](../papers/erdos-hanani-1962-problem1/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hanani-1962-problem1/STATEMENTS.md)

## Original source and attribution
- [Erdős–Hanani, On C₁-summability of series (1962), Problem 1, equation (37), printed p.10; Theorem 2 pp.4–6.](https://www.renyi.hu/~p_erdos/1962-11.pdf)

## Statement and platform acknowledgements
- [Paul Erdős](https://www.renyi.hu/~p_erdos/1962-11.pdf) — problem proposer. Joint Problem 1 with Haim Hanani; credited sufficiency at 2.
- [Haim Hanani](https://www.renyi.hu/~p_erdos/1962-11.pdf) — problem proposer. Joint Problem 1 with Paul Erdős; credited sufficiency at 2.

## Lean declarations

- `ErdosHanani1962.erdos_hanani_1962_problem1_counterexample`
- `ErdosHanani1962.erdos_hanani_1962_problem1_sharp`
- `ErdosHanani1962.erdos_hanani_1962_problem1_sharp_positive`
- `ErdosHanani1962.erdos_hanani_1962_problem1_negative_one`
- `ErdosHanani1962.erdos_hanani_1962_problem1_negative_one_plus`
- `ErdosHanani1962.erdos_hanani_1962_problem1_negative_variable_small`

## Cite this result

```bibtex
@misc{nistal2026erdoshanani1962problem1,
  author = {Nistal, Jaime},
  title = {{The sharp forward-mass coefficient in Erdős–Hanani's 1962 Problem 1}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
