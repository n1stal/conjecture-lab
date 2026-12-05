# Oscillating reciprocal polynomial approximation rates at order one

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Constructs an entire function of order one with a₀=1 and every Taylor coefficient strictly positive, whose actual uniform reciprocal polynomial approximation error on [0,∞) obeys λ_n≤2^{−floor(n/64)} in every positive degree. Consequently limsup λ_n^(1/n)≤2^(−1/128)<1, but liminf λ_n^(1/n)=0, disproving the original implication. The paper also establishes lower order one, lower type zero, upper type 1/e and limsup≥e^(−40) for the same function; these optional refinements are mathematical-only, not claimed machine-checked.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-reddy-1976-problem1/source/ReddyFinal.lean)
- [Paper (PDF)](../papers/erdos-reddy-1976-problem1/paper.pdf) · [LaTeX source](../papers/erdos-reddy-1976-problem1/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-reddy-1976-problem1/STATEMENTS.md)

## Original source and attribution
- [Erdős–Reddy, Problems and results in rational approximation (1976), Problem 1, printed p.32; repeated in Rational approximation, Advances in Mathematics 21 (1976), p.104.](https://www.renyi.hu/~p_erdos/1976-37.pdf#page=6)

## Statement and platform acknowledgements
- [Paul Erdős](https://www.renyi.hu/~p_erdos/1976-37.pdf#page=6) — problem proposer. Joint Problem 1 with A. R. Reddy.
- [A. R. Reddy](https://www.renyi.hu/~p_erdos/1976-41.pdf#page=27) — problem proposer. Joint Problem 1 repeated in the 1976 survey.

## Lean declarations

- `ErdosReddy1976.erdos_reddy1976_problem1_negative`
- `ErdosReddy1976.explicit_geometric_and_subsequence`
- `ErdosReddy1976.exact_growth_order`
- `ErdosReddy1976.rootError_limsup_lt_one`
- `ErdosReddy1976.rootError_liminf_zero`

## Cite this result

```bibtex
@misc{nistal2026erdosreddy1976problem1,
  author = {Nistal, Jaime},
  title = {{Oscillating reciprocal polynomial approximation rates at order one}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
