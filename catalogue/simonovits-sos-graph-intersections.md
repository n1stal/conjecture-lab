# Extremal families with prescribed graph intersections

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Complete graph intersections, ignoring isolated vertices: polynomial bounds for equal-path forests and square grids; log f(n,trees) ∼ n log n; a fixed invariant class of polynomial growth with no positive finite power-law asymptotic. The square-grid assertion does not resolve arbitrary product classes. Two polynomial intersection classes can have a superpolynomial union. The two classes in the strengthened construction contain only unions of even cycles. In contrast to square grids, Cartesian products of two polynomial classes need not have polynomial maxima; this does not classify graph products.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`b9bc833cf2201be759b5a86c8ebddfec0f00f996`](https://github.com/n1stal/conjecture-lab/tree/b9bc833cf2201be759b5a86c8ebddfec0f00f996)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/b9bc833cf2201be759b5a86c8ebddfec0f00f996/research/simonovits-sos-graph-intersections/source/SSOscFinal.lean)
- [Paper (PDF)](../papers/simonovits-sos-graph-intersections/paper.pdf) · [LaTeX source](../papers/simonovits-sos-graph-intersections/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/b9bc833cf2201be759b5a86c8ebddfec0f00f996/research/simonovits-sos-graph-intersections/STATEMENTS.md)

## Original source and attribution
- [1980 §7 Problems 7.1, 7.2 (square grids), 7.3 and 7.4, printed pp. 312–313 and the final union question of §6 (p. 312)](https://real.mtak.hu/110466/1/simonovits1980.pdf)

## Statement and platform acknowledgements
- [Miklós Simonovits and Vera T. Sós](https://real.mtak.hu/110466/1/simonovits1980.pdf) — Authors of the historical questions. 1980 §7 Problems 7.1, 7.2 (square grids), 7.3 and 7.4, printed pp. 312–313 and the final union question of §6 (p. 312)

## Lean declarations

- `SSGraphIntersections.polynomial_path_union_intersections`
- `SSGraphIntersections.polynomial_square_grid_intersections`
- `SSGraphIntersections.tree_intersections_log_asymptotic`
- `SSGraphIntersections.polynomial_intersections_without_power_asymptotic`
- `SSGraphIntersections.UnionCounterexample.polynomial_graph_classes_not_closed_under_union`
- `SSGraphIntersections.UnionCounterexample.polynomial_even_cycle_graph_classes_not_closed_under_union`
- `SSGraphIntersections.UnionCounterexample.even_cycle_union_exponential_root`
- `SSGraphIntersections.named_polynomial_graph_questions`
- `SSGraphIntersections.UnionCounterexample.cartesian_not_closed`

## Cite this result

```bibtex
@misc{nistal2026simonovitssosgraphintersections,
  author = {Nistal, Jaime},
  title = {{Extremal families with prescribed graph intersections}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/b9bc833cf2201be759b5a86c8ebddfec0f00f996},
  note = {Conjecture Lab, source commit b9bc833cf2201be759b5a86c8ebddfec0f00f996; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
