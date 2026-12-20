# Ordered spectral proximity forces adjacency rank at most five

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For n at least three, a finite simple undirected graph on 3n vertices has real adjacency rank at most five if the sum of squared differences between its decreasing ordered adjacency eigenvalues and (2n, 0, ..., 0, -n, -n) is strictly less than 2/3. This answers Jovanović, Sedlar and Škrekovski's Problem 21 without a connectedness requirement. The proof reduces to nonsingular principal submatrices of orders six or seven and uses exact Lean-checked finite certificates.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`7846ef85a0e0b394ab8d9afe80a00fce208dacd1`](https://github.com/n1stal/conjecture-lab/tree/7846ef85a0e0b394ab8d9afe80a00fce208dacd1)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/7846ef85a0e0b394ab8d9afe80a00fce208dacd1/Palomar/SpectralProblem21/Solution.lean)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000004&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45913280866)

## Original source and attribution
- [Ordered spectral proximity forces adjacency rank at most five](https://github.com/n1stal/conjecture-lab/blob/daeb9b8c8e5ad0941c6efe32267b2d752a7ec5d2/results/spectral-rank-problem-21/proof.md)
- [Disproving two conjectures on the cospectrality of complete tripartite graphs](https://arxiv.org/abs/2610.18636v2) (Section 5, Problem 21 and the displayed squared-distance formula immediately before it)

## External citations received
- [Spectral proximity forces adjacency rank at most five, AI Proof Watch assessment](https://aiproofwatch.com/updates/ordered-spectral-proximity-forces-adjacency-rank-at-most-five-5d5a85d1) (verified 2026-12-20). The source-based assessment cites the versioned Palomar entry and links the pinned proof materials. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000004&version=1).

## Lean declarations

- `ConjectureLab.SpectralProblem21Submission.problem_21`

## Cite this result

```bibtex
@misc{nistal2026spectralrankproblem21,
  author = {Nistal, Jaime},
  title = {{Ordered spectral proximity forces adjacency rank at most five}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000004&version=1},
  note = {Conjecture Lab, source commit 7846ef85a0e0b394ab8d9afe80a00fce208dacd1; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
