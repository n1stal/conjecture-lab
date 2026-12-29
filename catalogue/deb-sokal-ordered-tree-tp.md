# Deb–Sokal ordered phylogenetic-tree total positivity

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Proves all finite minors nonnegative for the ordered phylogenetic-tree triangle D and its row reversal, precisely Conjecture 4.17(a) and (b), in all dimensions. The coefficientwise Hankel question (c) remains open here.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`eeeed0d95935f9d639051ad48f39a32eaccd34ff`](https://github.com/n1stal/conjecture-lab/tree/eeeed0d95935f9d639051ad48f39a32eaccd34ff)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/eeeed0d95935f9d639051ad48f39a32eaccd34ff/PalomarPackages/DebSokalOrderedPhylo/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/eeeed0d95935f9d639051ad48f39a32eaccd34ff/PalomarPackages/DebSokalOrderedPhylo/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46819727996)

## Original source and attribution
- [Conjecture 4.17(a,b)](https://arxiv.org/html/2507.18959#S4)

## External citations received
- [Total positivity of the triangle of linearly ordered phylogenetic trees and its row reversal, Scott Schubr](https://zenodo.org/records/25638034/files/ordered_phylogenetic_tree_triangle_total_positivity_ed13.pdf#page=2) (verified 2026-12-29). Edition 13 · abstract, Theorem 1.1, pp. 1–3, [2] (p. 23). Schubr credits Nistal with the first proof of parts (a) and (b) of Deb and Sokal’s Conjecture 4.17. He added this attribution in edition 7. [Catalogue record](https://conjectures.nist.al/results/deb-sokal-ordered-tree-tp/).
- [A coefficientwise Turán inequality for Gegenbauer polynomials, Scott Schubr](https://zenodo.org/records/25644919/files/coefficientwise_turan_inequality_gegenbauer_polynomials_ed3.pdf#page=2) (verified 2026-12-29). Edition 3 · pp. 2, 14 · [9]. A second Schubr paper credits the proof of Deb and Sokal’s two ordered-tree assertions. [Catalogue record](https://conjectures.nist.al/results/deb-sokal-ordered-tree-tp/).

## Lean declarations

- `OrderedPhylo.ordered_triangle_tp`
- `OrderedPhylo.ordered_reversed_tp`

## Cite this result

```bibtex
@misc{nistal2026debsokalorderedtreetp,
  author = {Nistal, Jaime},
  title = {{Deb–Sokal ordered phylogenetic-tree total positivity}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/eeeed0d95935f9d639051ad48f39a32eaccd34ff},
  note = {Conjecture Lab, source commit eeeed0d95935f9d639051ad48f39a32eaccd34ff; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
