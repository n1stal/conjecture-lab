# The total modulus of the first power sums: two questions of Erdős (1983)

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For actual complex n-tuples with one marked unit-modulus entry and the other entries strictly inside the unit circle, the infimum f(n) of the sum of absolute first n power sums satisfies f(n)/log n→1/2. With the other entries strictly outside the unit circle, n/2≤F(n)≤n for all positive n. The universal bound n+1≤S exp(2S) holds with one unit-modulus entry. Both original questions are answered; the sharper additive expansion is mathematical-only and no exact exterior multiplicative constant or maximum-power-sum claim is made.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-1983-total-power-sum/source/PowerSumFinal.lean)
- [Paper (PDF)](../papers/erdos-1983-total-power-sum/paper.pdf) · [LaTeX source](../papers/erdos-1983-total-power-sum/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-1983-total-power-sum/STATEMENTS.md)

## Original source and attribution
- [Erdős, Problems and results on polynomials and interpolation (1983), §3, printed p.489](https://www.renyi.hu/~p_erdos/1983-24.pdf#page=5)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1983-24.pdf#page=5) — Original statement and attribution. Erdős, Problems and results on polynomials and interpolation (1983), §3, printed p.489; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos1983PowerSum.universal_total_bound`
- `Erdos1983PowerSum.sharp_universal_lower`
- `Erdos1983PowerSum.sharp_interior_upper`
- `Erdos1983PowerSum.exterior_total_lower`
- `Erdos1983PowerSum.exterior_total_upper_approx`
- `Erdos1983PowerSum.interior_inf_epsilon`
- `Erdos1983PowerSum.interior_inf_ratio`
- `Erdos1983PowerSum.interior_inf_diverges`
- `Erdos1983PowerSum.exterior_inf_bounds`

## Cite this result

```bibtex
@misc{nistal2026erdos1983totalpowersum,
  author = {Nistal, Jaime},
  title = {{The total modulus of the first power sums: two questions of Erdős (1983)}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
