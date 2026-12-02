# Dangniam–Han–Zhu: unbounded local measurement cover separation

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every k there is an actual finite simple graph with unrestricted local cover number exactly three but two-local-axis cover number greater than k. Explicit graph order for k≥3: 900000(2k+4)^4. Refutes source Conjecture 1 and proves a stronger arbitrary separation, including actual complete and incomplete measurement settings.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`f7f097893586512802ca269c422d33e4e8b7b899`](https://github.com/n1stal/conjecture-lab/tree/f7f097893586512802ca269c422d33e4e8b7b899)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/f7f097893586512802ca269c422d33e4e8b7b899/PalomarPackages/DangniamHanZhu/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/f7f097893586512802ca269c422d33e4e8b7b899/PalomarPackages/DangniamHanZhu/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46832591084)

## Original source and attribution
- [Conjecture 1, §VII.2](https://arxiv.org/html/2007.09713v1#S7.SS2)

## Lean declarations

- `QuantumCover.counterexample_family`
- `QuantumCover.not_conjecture1`
- `QuantumCover.partial_counterexample_family`
- `QuantumCover.not_conjecture1_partial`
- `QuantumCover.numeric_counterexample_family`
- `QuantumCover.source_conjecture1_false`
- `QuantumCover.unbounded_local_cover_gap_explicit`
- `QuantumCover.unbounded_local_cover_gap`

## Cite this result

```bibtex
@misc{nistal2026dangniamhanzhuunboundedgap,
  author = {Nistal, Jaime},
  title = {{Dangniam–Han–Zhu: unbounded local measurement cover separation}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/f7f097893586512802ca269c422d33e4e8b7b899},
  note = {Conjecture Lab, source commit f7f097893586512802ca269c422d33e4e8b7b899; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
