# Clarke odd effective dilates and balanced realization

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Conjecture 8.7 missing odd dilates; even cases credited to Stapledon. Example 5.6 refutes proposed dichotomy in Question 8.8; balanced realization and Conjecture 8.5 implication explicitly using prior Corollary 4.4.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`c85ab629424449be7e2cb2d0ebf5023759b76997`](https://github.com/n1stal/conjecture-lab/tree/c85ab629424449be7e2cb2d0ebf5023759b76997)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/c85ab629424449be7e2cb2d0ebf5023759b76997/PalomarPackages/ClarkeEffectiveDilates/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/c85ab629424449be7e2cb2d0ebf5023759b76997/PalomarPackages/ClarkeEffectiveDilates/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46918935431)

## Original source and attribution
- [Conjectures 8.5, 8.7; Question 8.8](https://arxiv.org/abs/2610.17988v1)

## External citations received
- [Clarke’s effectiveness of dilates, Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/0da447ef14060863ae569d5fcf170a2bc85b7b29/ResearchNotes/ClarkeEffectiveDilates.md#L7) (verified 2026-12-20). The research note credits the earlier odd-dilate proof and also links Section 3 for the dichotomy counterexample. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/blob/c85ab629424449be7e2cb2d0ebf5023759b76997/PalomarPackages/ClarkeEffectiveDilates/PROOF.md#1-odd-veronese-dominance).
- [Clarke’s coefficientwise Ehrhart inequality, Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/0da447ef14060863ae569d5fcf170a2bc85b7b29/ResearchNotes/ClarkeCoefficientwiseEhrhart.md#L3) (verified 2026-12-20). The alternate proof cites Section 4 as an earlier resolution of the full coefficientwise inequality. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/blob/c85ab629424449be7e2cb2d0ebf5023759b76997/PalomarPackages/ClarkeEffectiveDilates/PROOF.md#4-conjecture-85-exact-reduction-to-the-balanced-prior-case).
- [Stapledon equivariant Ehrhart, armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics/blob/76e191117130441805a5d3f68c1e4c34c4b7c325/results/stapledon-equivariant-ehrhart/README.md#L409-L412) (verified 2026-12-20). The related-work note names the exact Clarke catalogue entry and summarizes the three claims it attributes there. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab).

## Lean declarations

- `ClarkeDilates.clarke_odd_dilates`
- `ClarkeDilates.clarke_all_dilates_p_ge_q`
- `ClarkeDilates.clarke_example_effective_exact`
- `ClarkeDilates.clarke_balanced_realization`
- `ClarkeDilates.clarke_conjecture_8_5_from_corollary_4_4`

## Cite this result

```bibtex
@misc{nistal2026clarkeeffectivedilates,
  author = {Nistal, Jaime},
  title = {{Clarke odd effective dilates and balanced realization}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/c85ab629424449be7e2cb2d0ebf5023759b76997},
  note = {Conjecture Lab, source commit c85ab629424449be7e2cb2d0ebf5023759b76997; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
