# Counterexamples to Knill's weak matching and poset-density questions

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Both universal finite-poset questions in Knill's 1991 thesis are false on genuine finite lattices. Rank-three uniform matroid lattices fail the weak downward matching property for a fixed 17-element star for every n≥4, or a four-element star for n≥64. One fixed 29-element cyclic closure lattice fails the P-density property for every complete two-layer poset with r≥50 elements per layer; all-map count ≤29^(r+1) while filter-count times every eligible full-type count ≥32^r. Original ordinary Frankl one-point conjecture remains unaffected.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`09e61b4b3c04bb09bb98bdc924eae7365747fcda`](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/knill-1991-weak-matching-density/source/KnillDensityDisproof.lean)
- [Paper (PDF)](../papers/knill-1991-weak-matching-density/paper.pdf) · [LaTeX source](../papers/knill-1991-weak-matching-density/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/knill-1991-weak-matching-density/STATEMENTS.md)

## Original source and attribution
- [Knill 1991 dissertation, Section 4.2 printed p.54 and Section 4.8 printed p.73](https://arxiv.org/abs/math/9411220)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://arxiv.org/abs/math/9411220) — Original statement and attribution. Knill 1991 dissertation, Section 4.2 printed p.54 and Section 4.8 printed p.73; see manuscript bibliography and proof-package credits.

## Lean declarations

- `KnillWeak.knill_weak_downward_question_false`
- `KnillDensity.fixed_lattice_density_false`
- `KnillDensity.knill_density_question_false`
- `KnillWeak.rank_three_weak_downward_false`
- `KnillWeak.four_element_poset_failure`
- `KnillDensity.density_separation`

## Cite this result

```bibtex
@misc{nistal2026knill1991weakmatchingdensity,
  author = {Nistal, Jaime},
  title = {{Counterexamples to Knill's weak matching and poset-density questions}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda},
  note = {Conjecture Lab, source commit 09e61b4b3c04bb09bb98bdc924eae7365747fcda; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
