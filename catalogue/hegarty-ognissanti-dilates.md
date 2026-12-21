# A uniform one-sided dilate bound and bounded stability of 4-sum-free sets

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every finite nonnegative integer set A containing zero, |(4A−A)∩ℤ₊|≥4|A|−18433. This resolves Remark 5.2. The separately checked implication to Conjecture 1.3 uses the authors’ established asymptotic theorem as an explicit prior premise, not a standalone Lean proof of that prior theorem.

**Status:** Production mechanical verification passed; editorial service failed.
A registry listing is not independent human peer review.

**Immutable source:** [`4bb774e2152db289c926ec4bfac8de6ce97a77e0`](https://github.com/n1stal/conjecture-lab/tree/4bb774e2152db289c926ec4bfac8de6ce97a77e0)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/4bb774e2152db289c926ec4bfac8de6ce97a77e0/PalomarPackages/HegartyUniform/Solution.lean)
- [Paper (PDF)](../papers/hegarty-ognissanti-dilates/paper.pdf) · [LaTeX source](../papers/hegarty-ognissanti-dilates/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/4bb774e2152db289c926ec4bfac8de6ce97a77e0/PalomarPackages/HegartyUniform/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46798291053)

## Original source and attribution
- [Remark 5.2](https://arxiv.org/html/2611.41617v1#S5)

## External citations received
- [Hegarty–Ognissanti dilates, ARR external repository registry](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/registry/external-repositories.json#L163-L168) (verified 2026-12-20). The external registry lists the manuscript and Lean repository in its external materials. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/main/papers/hegarty-ognissanti-dilates).

## Lean declarations

- `HegartyOgnissanti.remark_5_2`
- `HegartyOgnissanti.explicit_uniform_bound`

## Cite this result

```bibtex
@misc{nistal2026hegartyognissantidilates,
  author = {Nistal, Jaime},
  title = {{A uniform one-sided dilate bound and bounded stability of 4-sum-free sets}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/4bb774e2152db289c926ec4bfac8de6ce97a77e0},
  note = {Conjecture Lab, source commit 4bb774e2152db289c926ec4bfac8de6ce97a77e0; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
