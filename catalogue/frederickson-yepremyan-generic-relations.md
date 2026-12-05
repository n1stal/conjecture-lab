# Generic equal sums and prescribed affine relations over finite fields

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Answers Questions 8.1 and 8.2 of Frederickson–Yepremyan (2026): generic solutions for the prescribed equal-sums relation over all finite fields at |A|≥C|V|^(1/k), with half-energy supersaturation; Q8.2 is false over F4 by simple binary affine configurations. The separately checked companion gives a square-root threshold for full-support affine words having an opposite pair and matching lower order over F4 for nonconstant words. All stated new conclusions have exact Lean endpoints. No claim about Question 8.3 or the prior integer theorem.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a617fb8baa9c7025b00a22921a7f5959b1f89f1f`](https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/frederickson-yepremyan-generic-relations/source/FYReleaseFinal.lean)
- [Paper (PDF)](../papers/frederickson-yepremyan-generic-relations/paper.pdf) · [LaTeX source](../papers/frederickson-yepremyan-generic-relations/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/frederickson-yepremyan-generic-relations/RELEASE-STATEMENTS.md)

## Original source and attribution
- [Frederickson–Yepremyan, Generic solutions to symmetric linear equations (2026), Questions 8.1 and 8.2; related prescribed-relation companion](https://arxiv.org/html/2610.02177v1#S8.SS1)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://arxiv.org/html/2610.02177v1#S8.SS1) — Original statement and attribution. Frederickson–Yepremyan, Generic solutions to symmetric linear equations (2026), Questions 8.1 and 8.2; related prescribed-relation companion; see manuscript bibliography and proof-package credits.

## Lean declarations

- `FYGeneric.lin_signs`
- `FYGeneric.question_eight_one`
- `FYGeneric.generic_supersaturation`
- `FYGeneric.binary_simple`
- `FYGeneric.binary_card`
- `FYGeneric.binary_no_odd`
- `FYGeneric.exponent_ceiling`
- `FYGeneric.question_eight_two`
- `FYGeneric.Prescribed.prescribed_opposite_pair`
- `FYGeneric.Prescribed.even_prescribed_square_root`
- `FYGeneric.Prescribed.involution_obstruction`
- `FYGeneric.Prescribed.involution_simple`
- `FYGeneric.Prescribed.fourth_nonconstant_lower`
- `FYGeneric.Prescribed.fourth_nonconstant_upper`
- `FYGeneric.Prescribed.fourth_nonconstant_lower_all`

## Cite this result

```bibtex
@misc{nistal2026fredericksonyepremyangenericrelations,
  author = {Nistal, Jaime},
  title = {{Generic equal sums and prescribed affine relations over finite fields}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f},
  note = {Conjecture Lab, source commit a617fb8baa9c7025b00a22921a7f5959b1f89f1f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
