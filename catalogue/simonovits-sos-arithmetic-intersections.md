# Two questions of Simonovits and T. Sós on arithmetic-progression intersections

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Whole pair intersections of size ≥2 that are progressions: the size of a family consisting entirely of nonprogressions is O(n^{3/2}), improving the historical 5/3 power. One absolute N suffices for every 2≤k<n: every extremizer on [n] for n≥N consists entirely of progressions. Not the all-n k=1 Erdős problem. An exact signed criterion, with infinitely many ties, determines when ordinary intervals are extremal; the transition slope is 3−2√2. The deficit from π²n²/24 has sharp uniform order n^(3/2)√(k−1).

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`b9bc833cf2201be759b5a86c8ebddfec0f00f996`](https://github.com/n1stal/conjecture-lab/tree/b9bc833cf2201be759b5a86c8ebddfec0f00f996)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/b9bc833cf2201be759b5a86c8ebddfec0f00f996/research/simonovits-sos-arithmetic-intersections/source/SSUnifFinal.lean)
- [Paper (PDF)](../papers/simonovits-sos-arithmetic-intersections/paper.pdf) · [LaTeX source](../papers/simonovits-sos-arithmetic-intersections/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/b9bc833cf2201be759b5a86c8ebddfec0f00f996/research/simonovits-sos-arithmetic-intersections/STATEMENTS.md)

## Original source and attribution
- [1980 §5, Theorem 5.2 and its remarks (printed p. 310); 1981 Theorem 2 after (3), and closing Problem 2](https://real.mtak.hu/110466/1/simonovits1980.pdf)

## Statement and platform acknowledgements
- [Miklós Simonovits and Vera T. Sós](https://real.mtak.hu/110466/1/simonovits1980.pdf) — Authors of the historical questions. 1980 §5, Theorem 5.2 and its remarks (printed p. 310); 1981 Theorem 2 after (3), and closing Problem 2
- [Miklós Simonovits and Vera T. Sós](https://doi.org/10.1016/S0195-6698(81)80044-3) — Foundational 1981 paper. Theorem 2 and the eventual extremizer question.
- [Tibor Szabó](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) — Prior extremal geometry. This package builds on his published 1999 theorem.
- [gdyan2022](https://github.com/lefttosolve2/open-math-agents/blob/e20a98c15999376de242292cfeaca1225453dc24/proofs/Erdos272.erdos_272.variants.szabo.lean) — Prior Lean formalization of Szabó’s theorem. Modularized Apache-licensed source, not author of these new arguments.
- [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9eff2f0c9a99a20a3509096edee655025c1c44f1/FormalConjectures/ErdosProblems/272.lean) — Formalization of arithmetic progression intersection definitions. Definition source. See bundled credits, license and notices.

## Lean declarations

- `SimonovitsSos.crooked_progression_intersections_three_halves`
- `SimonovitsSos.crooked_card_square_bound`
- `SimonovitsSos.exponent_five_thirds_not_sharp`
- `SimonovitsSos.eventually_all_extremizers_are_progressions`
- `SimonovitsSos.simonovits_sos_extremizer_question`
- `SimonovitsSos.eventually_attained_by_progressions`
- `SimonovitsSos.uniform_extremizer_purity`
- `SimonovitsSos.uniform_attained_by_progressions`
- `SimonovitsSos.phaseExact_band_maximum`
- `SimonovitsSos.phaseExact_band_ties`
- `SimonovitsSos.phaseExact_mixed_maximum`
- `SimonovitsSos.phaseExact_all_k_transition`
- `SimonovitsSos.phaseExact_infinitely_many_ties`
- `SimonovitsSos.uniform_basel_second_order`

## Cite this result

```bibtex
@misc{nistal2026simonovitssosarithmeticintersections,
  author = {Nistal, Jaime},
  title = {{Two questions of Simonovits and T. Sós on arithmetic-progression intersections}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/b9bc833cf2201be759b5a86c8ebddfec0f00f996},
  note = {Conjecture Lab, source commit b9bc833cf2201be759b5a86c8ebddfec0f00f996; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
