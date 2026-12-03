# Exact arbitrary-profile cross-state entanglement distillation and dilution

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every finite nonnegative cross-state branch profile, determine the exact completely PPT-preserving distillable rate, PPT and LOCC approximate cost, and uniform strong-converse thresholds. One-way LOCC achieves cost; irreversibility holds exactly when at least two branches have positive entanglement. Wang–Duan’s known special cases credited. Rains/REE companion results are mathematical proofs not fully Lean checked; no LOCC distillation or zero-error dilution claim.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`39314ef4cf8f8a7965a18c8412bbac940f18ee29`](https://github.com/n1stal/conjecture-lab/tree/39314ef4cf8f8a7965a18c8412bbac940f18ee29)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/39314ef4cf8f8a7965a18c8412bbac940f18ee29/research/cross-state-entanglement/lean/CrossSolution.lean)
- [Paper (PDF)](../papers/cross-state-entanglement/paper.pdf) · [LaTeX source](../papers/cross-state-entanglement/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/39314ef4cf8f8a7965a18c8412bbac940f18ee29/research/cross-state-entanglement/MATHEMATICAL-PROOF.md)

## Original source and attribution
- [Wang–Duan 2017, Propositions 2–3, prior uniform two-branch balanced case and restricted asymmetry](https://arxiv.org/abs/1606.09421v3)

## Statement and platform acknowledgements
- [Wang–Duan](https://arxiv.org/abs/1606.09421v3) — Prior exact uniform two-branch balanced case and cost/gap proof. Original known support certificate generalized; known special cases not claimed new.
- [Leditzky and coauthors](https://arxiv.org/abs/2202.08380v2) — Related cross-state channel representation. Further prior work and explicit attribution in the new manuscript.

## Lean declarations

- `PlatypusPPT.General.Cross.cross_operational_complete`

## Cite this result

```bibtex
@misc{nistal2026crossstateentanglement,
  author = {Nistal, Jaime},
  title = {{Exact arbitrary-profile cross-state entanglement distillation and dilution}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/39314ef4cf8f8a7965a18c8412bbac940f18ee29},
  note = {Conjecture Lab, source commit 39314ef4cf8f8a7965a18c8412bbac940f18ee29; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
