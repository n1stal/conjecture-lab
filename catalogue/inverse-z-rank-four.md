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
- [Inverse Z-Polynomial, Wolfram MathWorld](https://mathworld.wolfram.com/InverseZ-Polynomial.html) (verified 2026-12-02). The entry reports the rank-four Lean result and cites the immutable original audit; this is an external reference, not a human peer-review determination. [Original citation target](https://github.com/RokaSwK/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/results/inverse-z-rank-four/audit.md).
- [Strict log-concavity of inverse Z-polynomials under free extension and in odd rank with short circuits, Scott Schubr](https://zenodo.org/records/25597126/files/inverse_z_free_extension_log_concavity_ed3.pdf#page=2) (verified 2026-12-29). Edition 3 · pp. 2, 19 · [10]. Credits the result through rank four and the Lean formalization. [Catalogue record](https://conjectures.nist.al/results/inverse-z-rank-four/).
- [Log-concavity of inverse Z-polynomials of paving matroids, Luis Iansen](https://zenodo.org/records/25091351/files/ZInverse-I-Zenodo-Preprint-v0.8.pdf#page=8) (verified 2026-12-29). p. 8 · [9]. Acknowledges the rank-four result and explicitly says the present argument does not depend on it. [Catalogue record](https://conjectures.nist.al/results/inverse-z-rank-four/).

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
