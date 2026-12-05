# Wrong almost-everywhere limits of Lagrange interpolation at dense, equidistributed nodes

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** One continuous real f with 1<f<3 on [-1,1], and globally pairwise-distinct interior triangular interpolation nodes, gives vanishing mesh, empirical measures tending weakly to the uniform probability, uniformly bounded actual Lagrange interpolants, and convergence of the full interpolant sequence to zero almost everywhere. Thus the wrong-limit set has full Lebesgue measure. For every array with vanishing mesh and every continuous f, both the wrong-finite-limit set and the set where the error stays bounded away from zero are meagre. The optional Lipschitz construction in the manuscript is math-only.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/turan-erdos-1980-wrong-limit/source/WrongLimitFinal.lean)
- [Paper (PDF)](../papers/turan-erdos-1980-wrong-limit/paper.pdf) · [LaTeX source](../papers/turan-erdos-1980-wrong-limit/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/turan-erdos-1980-wrong-limit/STATEMENTS.md)

## Original source and attribution
- [Problems and results on polynomials and interpolation (1980), p.390; Turán’s wrong-limit question](https://www.renyi.hu/~p_erdos/1980-31.pdf)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1980-31.pdf) — Original statement and attribution. Problems and results on polynomials and interpolation (1980), p.390; Turán’s wrong-limit question; see manuscript bibliography and proof-package credits.

## Lean declarations

- `TuranErdos1980.awaySet_meagre`
- `TuranErdos1980.wrongLimitSet_meagre`
- `TuranErdos1980.turan_erdos1980_wrong_limit_dense_uniform`
- `TuranErdos1980.turan_erdos1980_wrong_limit_negative`

## Cite this result

```bibtex
@misc{nistal2026turanerdos1980wronglimit,
  author = {Nistal, Jaime},
  title = {{Wrong almost-everywhere limits of Lagrange interpolation at dense, equidistributed nodes}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
