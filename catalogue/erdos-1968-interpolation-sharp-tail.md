# The sharp large-level tail of bounded-data Lagrange interpolation

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The original eventual uniform extremal functional E(A), for real polynomials of degree<n bounded by 1 at arbitrary distinct real row nodes in [-1,1], has sharp order A^(-1/2) exp(-πA/2) as A→∞. Matching upper and lower bounds use true strict real-x Lebesgue superlevel sets and an actual single-polynomial eventual witness, with exact original quantifier equivalence. No exact finite-A value or leading multiplicative constant claimed.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-1968-interpolation-sharp-tail/source/TailFinal.lean)
- [Paper (PDF)](../papers/erdos-1968-interpolation-sharp-tail/paper.pdf) · [LaTeX source](../papers/erdos-1968-interpolation-sharp-tail/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-1968-interpolation-sharp-tail/STATEMENTS.md)

## Original source and attribution
- [Mathematica (Cluj) 10 (33) (1968), pp.65–73, especially pp.67–68](https://www.renyi.hu/~p_erdos/1967-20.pdf)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1967-20.pdf) — Original statement and attribution. Mathematica (Cluj) 10 (33) (1968), pp.65–73, especially pp.67–68; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos1968Tail.E_eq_sup_eventual_polynomials`
- `Erdos1968Tail.erdos1968_p68_sharp_order`
- `Erdos1968Tail.erdos1968_p68_eventually_positive`
- `Erdos1968Tail.actual_polynomial_eventual_lower`

## Cite this result

```bibtex
@misc{nistal2026erdos1968interpolationsharptail,
  author = {Nistal, Jaime},
  title = {{The sharp large-level tail of bounded-data Lagrange interpolation}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
