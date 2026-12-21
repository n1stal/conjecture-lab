# Inverse Z-polynomial log-concavity through rank four

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For any matroid on a finite ambient type of rank at most four, the inverse Z-polynomial has positive coefficients through rank and is log-concave. The proof uses a rank-four deletion inequality on flat incidences.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`fba1c28396deea5482f5f38f077c6117c49dbf8e`](https://github.com/n1stal/conjecture-lab/tree/fba1c28396deea5482f5f38f077c6117c49dbf8e)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/results/inverse-z-rank-four/audit.md)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000061&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45876926926)

## Original source and attribution
- [Log-concavity of inverse Z-polynomials through rank four](https://github.com/RokaSwK/conjecture-lab/blob/2d4a42f91c4a0419edf49c1264d979cd65806189/problems/inverse-z-rank-four.md)
- [The inverse Z-polynomial of a matroid](https://arxiv.org/abs/2507.01332v1) (Conjecture 1.5 and Theorem 1.6)
- [Inverse Kazhdan–Lusztig polynomials of matroids under deletion](https://arxiv.org/abs/2510.01086v2) (Theorem 2.2)

## Related proofs of the same original problem
- [Combined problem record](problems/inverse-z-log-concavity.md)

## External citations received
- [Inverse Z-Polynomial, Wolfram MathWorld](https://mathworld.wolfram.com/InverseZ-Polynomial.html) (verified 2026-12-20). The entry reports the rank-four Lean result and cites the immutable original audit; this is an external reference, not a human peer-review determination. [Original citation target](https://github.com/RokaSwK/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/results/inverse-z-rank-four/audit.md).
- [Strict log-concavity of inverse Z-polynomials under free extension and in odd rank with short circuits, Scott Schubr (Zenodo preprint, edition 2)](https://doi.org/10.5281/zenodo.25037532) (verified 2026-12-20). Section 1 and reference [10] cite the rank-four Lean result by repository and directory. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/main/results/inverse-z-rank-four).
- [Log-concavity of inverse Z-polynomials of paving matroids, Luis Iansen (Zenodo preprint)](https://doi.org/10.5281/zenodo.25091351) (verified 2026-12-20). Discussion and reference [9] cite the rank-four report by its full commit and say its build was not reproduced. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/fba1c28396deea5482f5f38f077c6117c49dbf8e).
- [Consequential problem shortlist, Cole Dexter Research](https://github.com/cole-dexter/research/blob/105343b0dedea00468e69f70e2a1dd598fdeb46b/notes/consequential-problem-shortlist-2026-11-30.md#L21) (verified 2026-12-20). The shortlist credits the rank-four Lean proof and links the original audit. External reference, not peer review. [Original citation target](https://github.com/RokaSwK/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/results/inverse-z-rank-four/audit.md).
- [Inverse Z-polynomial log-concavity through rank four, AI Proof Watch assessment](https://aiproofwatch.com/updates/inverse-z-polynomial-log-concavity-through-rank-four-71ab59f2) (verified 2026-12-20). The source-based assessment cites the pinned formal package and the versioned Palomar record. External reference, not peer review. [Original citation target](https://github.com/RokaSwK/conjecture-lab/tree/fba1c28396deea5482f5f38f077c6117c49dbf8e).

## Lean declarations

- `ConjectureLab.Submission.inverse_z_rank_at_most_four`

## Cite this result

```bibtex
@misc{nistal2026inversezrankfour,
  author = {Nistal, Jaime},
  title = {{Inverse Z-polynomial log-concavity through rank four}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000061&version=1},
  note = {Conjecture Lab, source commit fba1c28396deea5482f5f38f077c6117c49dbf8e; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
