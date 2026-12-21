# Kravitz’s Schur-coefficient question: every non-hook has a negative witness

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every non-hook partition there is a complete multipartite graph of the same order with negative coefficient at that partition in its chromatic symmetric function. The prior hook-positive direction is Kaliszewski’s theorem, not new.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`573189e35fc6c525fcb65a231993c54f1da48df7`](https://github.com/n1stal/conjecture-lab/tree/573189e35fc6c525fcb65a231993c54f1da48df7)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/573189e35fc6c525fcb65a231993c54f1da48df7/PalomarPackages/KravitzSchurPartitions/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/573189e35fc6c525fcb65a231993c54f1da48df7/PalomarPackages/KravitzSchurPartitions/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46942781122)

## Original source and attribution
- [Section 1.2, final paragraph](https://arxiv.org/abs/2606.10176)

## External citations received
- [Sharp Schur support bounds for complete multipartite graphs, Haobo Ma and Wenlin Zhang (Zenodo preprint)](https://doi.org/10.5281/zenodo.25436754) (verified 2026-12-20). Reference [6] cites the written proof and the text separately links the Lean nonhook theorem. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/blob/573189e35fc6c525fcb65a231993c54f1da48df7/PalomarPackages/KravitzSchurPartitions/PROOF.md).

## Lean declarations

- `Kravitz.kravitz_nonhook_schur_negative`

## Cite this result

```bibtex
@misc{nistal2026kravitzschurnonhooks,
  author = {Nistal, Jaime},
  title = {{Kravitz’s Schur-coefficient question: every non-hook has a negative witness}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/573189e35fc6c525fcb65a231993c54f1da48df7},
  note = {Conjecture Lab, source commit 573189e35fc6c525fcb65a231993c54f1da48df7; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
