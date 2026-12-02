# Exact reduction to Q-graph recognition

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every linear cubic 3-dimensional matching instance the conflict graph is 6-regular with least eigenvalue −3 and QP value N; Q membership holds exactly when a perfect matching exists. Lean verifies the full reduction equivalence and parameters. The written NP-completeness consequence uses cited prior matching hardness and a PSD certificate, not a separate Lean complexity theorem.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5`](https://github.com/n1stal/conjecture-lab/tree/8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5/PalomarPackages/CardosoRecognition/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5/PalomarPackages/CardosoRecognition/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46820747264)

## Original source and attribution
- [Section 4, recognition question](https://arxiv.org/abs/1811.05516v1)

## Lean declarations

- `Cardoso.MatchingReduction.Instance.reduction_parameters`

## Cite this result

```bibtex
@misc{nistal2026cardosoqrecognitionreduction,
  author = {Nistal, Jaime},
  title = {{Exact reduction to Q-graph recognition}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5},
  note = {Conjecture Lab, source commit 8d5feb6f5d8e2d2e0697a8dea3de43e50a5b7df5; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
