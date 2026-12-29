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
- [Sharp Schur support bounds for complete multipartite graphs: Extending Newton's answer to Kravitz's nonhook Schur question, Haobo Ma & Wenlin Zhang](https://zenodo.org/records/25436754/files/note-v1.pdf#page=4) (verified 2026-12-29). p. 4 · [6]. Compares Nistal’s proof of the nonhook result with the other known arguments. [Catalogue record](https://conjectures.nist.al/results/kravitz-schur-nonhooks/).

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
