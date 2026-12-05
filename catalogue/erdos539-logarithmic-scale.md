# The logarithmic correction scale in Erdős’s cofactor-set problem

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Research progress on Erdős #539: for every sufficiently large n, the literal zero-inclusive cofactor threshold is at least sqrt(n) exp(sqrt(log n)/64000). Together with the credited prior upper bound for positive integer sets, this yields H(n)=sqrt(n) exp(Θ(sqrt(log n))). The new lower bound is Lean verified; the prior upper is recalled with attribution. The exact multiplicative Θ-order and optimal exponent coefficient remain open; no stronger mathematical-only coefficient claim is included.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`09e61b4b3c04bb09bb98bdc924eae7365747fcda`](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale/lean/SharpSolution.lean)
- [Paper (PDF)](../papers/erdos539-logarithmic-scale/paper.pdf) · [LaTeX source](../papers/erdos539-logarithmic-scale/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale/STATEMENTS.md)

## Original source and attribution
- [Erdős, Problems and results on combinatorial number theory (1973), p.125 §5; numbered Erdős Problem 539](https://www.renyi.hu/~p_erdos/1973-21.pdf)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1973-21.pdf) — Original statement and attribution. Erdős, Problems and results on combinatorial number theory (1973), p.125 §5; numbered Erdős Problem 539; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos539Sharp.finite_log_growth`
- `Erdos539Sharp.small_projection`
- `Erdos539Sharp.positive_cofactor_log`
- `Erdos539Sharp.erdos539_sqrtlog_lower`

## Cite this result

```bibtex
@misc{nistal2026erdos539logarithmicscale,
  author = {Nistal, Jaime},
  title = {{The logarithmic correction scale in Erdős’s cofactor-set problem}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda},
  note = {Conjecture Lab, source commit 09e61b4b3c04bb09bb98bdc924eae7365747fcda; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
