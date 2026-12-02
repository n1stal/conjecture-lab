# Pham–Timmins Conjecture 3.4 is false: non-Noetherianity of the Witt Euler centralizer

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Over every characteristic-zero field, the Euler centralizer in the universal enveloping algebra of the one-sided Witt algebra is not right Noetherian. The written proof identifies the centralizer with the degree-zero subalgebra using the source grading; that identification is not a separate Lean theorem.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`1c9e18a5f7d091047446a994776424f676c0d044`](https://github.com/n1stal/conjecture-lab/tree/1c9e18a5f7d091047446a994776424f676c0d044)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/1c9e18a5f7d091047446a994776424f676c0d044/PalomarPackages/WittEuler/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/1c9e18a5f7d091047446a994776424f676c0d044/PalomarPackages/WittEuler/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46806374211)

## Original source and attribution
- [Conjecture 3.4; Definition 2.12](https://arxiv.org/html/2510.00756v1#S3)

## Statement and platform acknowledgements
- [Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2510.00756.lean) — Original Lean statement author. Original complex-field statement.
- [Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/177964) — Original statement and proof submission platform. Jaime Nistal’s Codex-assisted original complex-field refutation; Conjecture Lab independently replayed and generalized it to every characteristic-zero field.

## Lean declarations

- `WittEuler.not_right_noetherian`
- `WittEuler.conjecture_false`

## Cite this result

```bibtex
@misc{nistal2026witteulercentralizer,
  author = {Nistal, Jaime},
  title = {{Pham–Timmins Conjecture 3.4 is false: non-Noetherianity of the Witt Euler centralizer}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/1c9e18a5f7d091047446a994776424f676c0d044},
  note = {Conjecture Lab, source commit 1c9e18a5f7d091047446a994776424f676c0d044; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
