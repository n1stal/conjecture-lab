# The convergence set of signed arithmetic means of Chebyshev interpolation has full Hausdorff dimension

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every continuous real function on [−1,1], the set where the signed cross-row arithmetic means of Lagrange interpolants on the fixed Chebyshev roots converge to it has Hausdorff dimension one in every nontrivial open subinterval. This answers the distinct 1991 everywhere-divergence question negatively and leaves the known almost-everywhere divergence theorem unaffected. No positive measure or common set for all continuous functions is claimed; the countable-family corollary is mathematical-only.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`2eb870ad66f98a7ff0d8d855a92b9a23355c2e23`](https://github.com/n1stal/conjecture-lab/tree/2eb870ad66f98a7ff0d8d855a92b9a23355c2e23)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/2eb870ad66f98a7ff0d8d855a92b9a23355c2e23/research/erdos-1991-fixed-chebyshev-dimension/source/FixedChebFinal.lean)
- [Paper (PDF)](../papers/erdos-1991-fixed-chebyshev-dimension/paper.pdf) · [LaTeX source](../papers/erdos-1991-fixed-chebyshev-dimension/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/2eb870ad66f98a7ff0d8d855a92b9a23355c2e23/research/erdos-1991-fixed-chebyshev-dimension/STATEMENTS.md)

## Original source and attribution
- [Erdős, Problems and results on polynomials and interpolation (1991), printed p.254](https://old.renyi.hu/bolyai_archivum/58.PDF#page=255)

## Statement and platform acknowledgements
- [Paul Erdős](https://old.renyi.hu/bolyai_archivum/58.PDF#page=255) — Author of the original historical question. Erdős, Problems and results on polynomials and interpolation (1991), printed p.254
- [László Szili and Péter Vértesi](https://www.impan.pl/shop/publication/transaction/download/product/86006#page=8) — 2011 restatement of the open problem. Problem 4.6(D), printed p.258; prior almost-everywhere divergence theorem is unaffected.

## Lean declarations

- `Erdos1991Cesaro.FixedCheb.fixed_chebyshev_local_full_dimension`
- `Erdos1991Cesaro.FixedCheb.fixed_chebyshev_local_convergence_point`

## Cite this result

```bibtex
@misc{nistal2026erdos1991fixedchebyshevdimension,
  author = {Nistal, Jaime},
  title = {{The convergence set of signed arithmetic means of Chebyshev interpolation has full Hausdorff dimension}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/2eb870ad66f98a7ff0d8d855a92b9a23355c2e23},
  note = {Conjecture Lab, source commit 2eb870ad66f98a7ff0d8d855a92b9a23355c2e23; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
