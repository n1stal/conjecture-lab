# Pham–Timmins Conjecture 3.4 is false: non-Noetherianity of the Witt Euler centralizer

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Over every characteristic-zero field, the Euler centralizer in the universal enveloping algebra of the one-sided Witt algebra is neither left nor right Noetherian. The written proof identifies the centralizer with the degree-zero subalgebra using the source grading; that identification is not a separate Lean theorem.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`ee01b09380f63c5cd7fc8a8e6b072b16226d36e4`](https://github.com/n1stal/conjecture-lab/tree/ee01b09380f63c5cd7fc8a8e6b072b16226d36e4)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/ee01b09380f63c5cd7fc8a8e6b072b16226d36e4/PalomarPackages/WittEuler/Solution.lean)
- [Paper (PDF)](../papers/witt-euler-centralizer/paper.pdf) · [LaTeX source](../papers/witt-euler-centralizer/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/ee01b09380f63c5cd7fc8a8e6b072b16226d36e4/PalomarPackages/WittEuler/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47059586386)

## Original source and attribution
- [Conjecture 3.4; Definition 2.12](https://arxiv.org/html/2510.00756v1#S3)

## Statement and platform acknowledgements
- [Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2510.00756.lean) — Original Lean statement author. Original complex-field statement.
- [Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/177964) — Original statement and proof submission platform. Jaime Nistal’s Codex-assisted original complex-field refutation; Conjecture Lab independently replayed and generalized it to every characteristic-zero field.
- [Earlier immutable Conjecture Lab proof](https://github.com/n1stal/conjecture-lab/tree/1c9e18a5f7d091047446a994776424f676c0d044/PalomarPackages/WittEuler) — Prior version. Right-sided general refutation; superseded for submission by the stronger both-sided proof. Original pin remains public.

## Earlier verified versions
- Earlier verified proof, with prior Lean work cited in the previous metadata form: [proof](https://github.com/n1stal/conjecture-lab/blob/b8ec3b68fdb9de0e918bae8244f0da4f24c29170/PalomarPackages/WittEuler/PROOF.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/46807610289)

## Lean declarations

- `WittEuler.not_left_noetherian`
- `WittEuler.not_right_noetherian`
- `WittEuler.conjecture_false`

## Cite this result

```bibtex
@misc{nistal2026witteulercentralizer,
  author = {Nistal, Jaime},
  title = {{Pham–Timmins Conjecture 3.4 is false: non-Noetherianity of the Witt Euler centralizer}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/ee01b09380f63c5cd7fc8a8e6b072b16226d36e4},
  note = {Conjecture Lab, source commit ee01b09380f63c5cd7fc8a8e6b072b16226d36e4; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
