# The Wigner inner-interference identity does not characterize physical states

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Van Herstraeten–Cerf’s 2025 Appendix B question answered negatively: an actual real normalized phase-space function obeys the exact Lebesgue inner-interference identity, but its inverse Weyl kernel has a strictly negative quadratic form on an explicit compact smooth test. Seven fresh strict Lean modules; separated-packet phase classification, unbounded negativity, Lp closeness, moments and finite-Fock rigidity companions are math-only.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`c031bc315bb9dfb7b155d857d6e9caeece436442`](https://github.com/n1stal/conjecture-lab/tree/c031bc315bb9dfb7b155d857d6e9caeece436442)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/c031bc315bb9dfb7b155d857d6e9caeece436442/research/wigner-inner-interference/lean/InnerRaw.lean)
- [Paper (PDF)](../papers/wigner-inner-interference/paper.pdf) · [LaTeX source](../papers/wigner-inner-interference/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/c031bc315bb9dfb7b155d857d6e9caeece436442/research/wigner-inner-interference/PROOF-AND-SOURCE.md)

## Original source and attribution
- [Phys. Rev. A 112, 062207 (2025), Appendix B p.062207-10; arXiv:2411.05562v2 eq.22](https://doi.org/10.1103/1ftk-dm7l)

## Statement and platform acknowledgements
- [Zacharie Van Herstraeten and Nicolas J. Cerf](https://doi.org/10.1103/1ftk-dm7l) — Original 2025 inner interference sufficiency question and interference identity. Exact Appendix B real normalized statement, no pointwise nonnegative assumption. Janssen and Hlawatsch antecedents credited in the paper.

## Lean declarations

- `InnerInterference.appendixB_raw_counterexample`
- `InnerInterference.actual_inner_counterexample`

## Cite this result

```bibtex
@misc{nistal2026wignerinnerinterference,
  author = {Nistal, Jaime},
  title = {{The Wigner inner-interference identity does not characterize physical states}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/c031bc315bb9dfb7b155d857d6e9caeece436442},
  note = {Conjecture Lab, source commit c031bc315bb9dfb7b155d857d6e9caeece436442; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
