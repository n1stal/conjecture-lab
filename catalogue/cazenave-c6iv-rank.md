# Cazenave Conjecture 6(iv): adjacency-rank lower bound on the Randić index

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every connected finite simple graph on at least two vertices, R(G)≥(3/2)√rank(A)+1−(3/2)√2. This is the second (adjacency-rank) inequality of Conjecture 6(iv), not both clauses.

**Status:** Production mechanical verification passed; editorial service failed.
A registry listing is not independent human peer review.

**Immutable source:** [`b3df77d871e2ef0702b26219c9bc060c37897c32`](https://github.com/n1stal/conjecture-lab/tree/b3df77d871e2ef0702b26219c9bc060c37897c32)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/b3df77d871e2ef0702b26219c9bc060c37897c32/PalomarPackages/CazenaveRank/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/b3df77d871e2ef0702b26219c9bc060c37897c32/PalomarPackages/CazenaveRank/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46789958347)

## Original source and attribution
- [Conjecture 6(iv), rank clause](https://arxiv.org/html/2611.03879v1#S7)

## External citations received
- [Randić Bounds for Rank and Radius, Wangchaohong Ke](https://github.com/aaddbda/cazenave-spectral-disproofs-lean/blob/d3064626562f54f56284282a20787edd77647d69/paper/cazenave_batch_disproofs.tex#L147) (verified 2026-12-29). TeX lines 147, 418 · bibliography key nistal. Ke compares the determinant arguments and links to Nistal’s result on adjacency rank. Zenodo archives the source code. [Catalogue record](https://conjectures.nist.al/results/cazenave-c6iv-rank/).

## Lean declarations

- `CazenaveRank.cazenave_conjecture_6_iv_rank`

## Cite this result

```bibtex
@misc{nistal2026cazenavec6ivrank,
  author = {Nistal, Jaime},
  title = {{Cazenave Conjecture 6(iv): adjacency-rank lower bound on the Randić index}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/b3df77d871e2ef0702b26219c9bc060c37897c32},
  note = {Conjecture Lab, source commit b3df77d871e2ef0702b26219c9bc060c37897c32; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
