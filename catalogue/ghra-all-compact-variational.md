# An exact variational law for the maximum number of components of polynomial lemniscates

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every nonempty compact K, the maximal actual open unit lemniscate component count of monic degree-n polynomials with all roots in K, divided by n, converges to the maximal nonnegative extended logarithmic-potential mass over Borel probability measures on K. This weak maximum is attained and equals the strict-positive-mass supremum, including arbitrary atomic root laws. Resolves Ghosh thesis 2025 Question 1 beyond nice compacts. Arbitrary exponential levels and spatial profile remain math-only.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`12838637c09810385e85406a4f9ef985c70c0ed2`](https://github.com/n1stal/conjecture-lab/tree/12838637c09810385e85406a4f9ef985c70c0ed2)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/12838637c09810385e85406a4f9ef985c70c0ed2/research/ghra-all-compact-variational/source/GHRAAllFinal.lean)
- [Paper (PDF)](../papers/ghra-all-compact-variational/paper.pdf) · [LaTeX source](../papers/ghra-all-compact-variational/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/12838637c09810385e85406a4f9ef985c70c0ed2/research/ghra-all-compact-variational/STATEMENTS.md)

## Original source and attribution
- [Chapter 4, printed p.62, Question 1; Chapter 3, p.43, Remark 3.2.2](https://drive.google.com/file/d/1iBYlIHhb3trBE3FcFBOMv0Se_rBkcEMO/view)

## Statement and platform acknowledgements
- [Subhajit Ghosh](https://drive.google.com/file/d/1iBYlIHhb3trBE3FcFBOMv0Se_rBkcEMO/view) — Author of the original thesis questions. Chapter 4, printed p.62, Question 1; Chapter 3, p.43, Remark 3.2.2
- [Subhajit Ghosh and Koushik Ramachandran](https://arxiv.org/abs/2312.13673) — Prior deterministic lemniscate results. JMAA 2024; prior special cases and set-dependent gap credited.

## Lean declarations

- `GHRAOne.weakLimit_component_upper`
- `GHRAOne.all_compact_component_variational`

## Cite this result

```bibtex
@misc{nistal2026ghraallcompactvariational,
  author = {Nistal, Jaime},
  title = {{An exact variational law for the maximum number of components of polynomial lemniscates}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/12838637c09810385e85406a4f9ef985c70c0ed2},
  note = {Conjecture Lab, source commit 12838637c09810385e85406a4f9ef985c70c0ed2; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
