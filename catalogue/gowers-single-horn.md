# Frankl’s conjecture for one disjunction per antecedent

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full affirmative answer to Timothy Gowers’ explicit 2016 FUNC3 question: in the actual finite family of all subsets satisfying one Horn disjunction x∈A ⇒ A∩B_x≠∅ per antecedent, any nonempty support has an element in at least half the satisfying sets. Stronger every minimal nonempty satisfying core has mean membership at least half. Literal finite-set semantics, exact four-module staged and fresh byte-identical strict replay, only standard axioms and independent mathematical audit. The two-disjunction equivalence to unrestricted Frankl is mathematical context, not a verified separate endpoint; full Frankl remains open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a377a32d537e3927efd450a46c5600d59734c9a4`](https://github.com/n1stal/conjecture-lab/tree/a377a32d537e3927efd450a46c5600d59734c9a4)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a377a32d537e3927efd450a46c5600d59734c9a4/research/gowers-single-horn/lean/HornSingleMain.lean)
- [Paper (PDF)](../papers/gowers-single-horn/paper.pdf) · [LaTeX source](../papers/gowers-single-horn/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a377a32d537e3927efd450a46c5600d59734c9a4/research/gowers-single-horn/PROOF-AND-PRIORITY.md)

## Original source and attribution
- [Timothy Gowers, FUNC3 (13 February 2016), Natural questions that arise: one Horn disjunction per antecedent](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/)

## Statement and platform acknowledgements
- [Timothy Gowers](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/) — Original 2016 Polymath FUNC3 question. Full one-disjunction case, not unrestricted Frankl.
- [V. Lozin and V. Zamaraev](https://doi.org/10.1016/j.jcta.2023.105818) — Related prior Horn Boolean function approach. 2024 quadratic-implicant/submodular case is distinct from arbitrary disjunction lengths here.

## Earlier verified versions
- Independent hosted comparison of the actual Gowers single-Horn answer: [proof](https://github.com/n1stal/conjecture-lab/blob/98d3b9811337b03b8b099719ce57afedc575296c/PalomarPackages/GowersHorn/README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47276356974)

## Lean declarations

- `HornSingle.gowers_one_disjunction`
- `HornSingle.original_gowers_question`
- `HornSingle.minimal_core_balance`

## Cite this result

```bibtex
@misc{nistal2026gowerssinglehorn,
  author = {Nistal, Jaime},
  title = {{Frankl’s conjecture for one disjunction per antecedent}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a377a32d537e3927efd450a46c5600d59734c9a4},
  note = {Conjecture Lab, source commit a377a32d537e3927efd450a46c5600d59734c9a4; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
