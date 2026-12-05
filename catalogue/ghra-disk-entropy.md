# An exact entropy law for the maximum number of lemniscate components in disks

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every radius r≥0, actual maximal normalized component count tends to 0 for r≤1/2, to 1 for r≥1, and to 1−β for 1/2<r<1, where ((1+β)log(1+β)+(1−β)log(1−β))/2=−log r. Same limit for every compact circle–disk sandwich. Proper annulus and disk have the same strictly intermediate limit, refuting strict monotonicity. Resolves thesis Questions 2 and 3; prior weighted law credited, optimizer-shape/general single-outlier law math-only.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`12838637c09810385e85406a4f9ef985c70c0ed2`](https://github.com/n1stal/conjecture-lab/tree/12838637c09810385e85406a4f9ef985c70c0ed2)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/12838637c09810385e85406a4f9ef985c70c0ed2/research/ghra-disk-entropy/source/GHRAEntropyFinal.lean)
- [Paper (PDF)](../papers/ghra-disk-entropy/paper.pdf) · [LaTeX source](../papers/ghra-disk-entropy/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/12838637c09810385e85406a4f9ef985c70c0ed2/research/ghra-disk-entropy/STATEMENTS.md)

## Original source and attribution
- [Chapter 4, printed p.62, Questions 2 and 3; historical EHP 1958 Problem 6](https://drive.google.com/file/d/1iBYlIHhb3trBE3FcFBOMv0Se_rBkcEMO/view)

## Statement and platform acknowledgements
- [Subhajit Ghosh](https://drive.google.com/file/d/1iBYlIHhb3trBE3FcFBOMv0Se_rBkcEMO/view) — Author of the original thesis questions. Chapter 4, printed p.62, Questions 2 and 3; historical EHP 1958 Problem 6
- [Subhajit Ghosh and Koushik Ramachandran](https://arxiv.org/abs/2312.13673) — Prior deterministic lemniscate results. JMAA 2024; prior special cases and set-dependent gap credited.
- [Bourgade, Nikeghbali and Rouault; Pritsker; Dubickas and Pritsker](https://arxiv.org/abs/0804.4512) — Prior weighted equilibrium density. Prior pinned-charge distribution; novel contribution here is deterministic extremal comparison. Additional references in paper.

## Lean declarations

- `GHRAOne.entropy_good_mass_upper`
- `GHRAOne.entropy_sandwich_component_ratio`
- `GHRAOne.disk_entropy_component_ratio`
- `GHRAOne.disk_entropy_interior`
- `GHRAOne.entropy_annulus_disk_proper_equal`

## Cite this result

```bibtex
@misc{nistal2026ghradiskentropy,
  author = {Nistal, Jaime},
  title = {{An exact entropy law for the maximum number of lemniscate components in disks}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/12838637c09810385e85406a4f9ef985c70c0ed2},
  note = {Conjecture Lab, source commit 12838637c09810385e85406a4f9ef985c70c0ed2; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
