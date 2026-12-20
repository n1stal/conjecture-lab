# Open research notebooks

**Jaime Nistal** · AI-assisted mathematical research with OpenAI Codex

This is the working side of Conjecture Lab: open problems, proof attempts, intermediate lemmas, failed routes, and unresolved gaps. It is separate from the [verified-results catalogue](../results-index.md) and [completed manuscripts](../papers/README.md).

We aim for full solutions to consequential problems. A notebook stays available even if the approach stalls. The notes are not claims of priority or peer review, and no entry below is a completed discovery.

## Lossless compression

The [first Hutter Prize notebook](https://conjectures.nist.al/notebooks/hutter-prize/)
measures what happened to the redirect block when the neural model shrank.
[Two copies of one model](brainfreeze-weight-repacking/README.md) instead
tests a different way of storing the same weights. Its
[interactive notebook](https://conjectures.nist.al/notebooks/two-copies/)
accounts for both loaders and the fixed text packet. Neither experiment
establishes a new compression score.

## Active problems

| Problem | Area | Status | Current approach |
| --- | --- | --- | --- |
| [Erdős #617: balanced edge colourings](erdos-617.md) | Graph theory | Open | Minimal Hall witnesses, near-clique structure, global edge budgets |
| [Frankl’s union-closed sets conjecture](frankl-union-closed.md) | Extremal combinatorics | Open | Union-preserving amplification, conditional entropy, lattice structure |
| [Spin alignment](spin-alignment.md) | Quantum information | Open | Entropy comparison, tensor-cylinder Gram determinants and exterior powers |
| [Absolute PPT versus absolute separability](absolute-ppt.md) | Quantum entanglement | Open | Spectral majorization, witness rigidity, structured positive maps |
| [Bipartite Bell facets and quantum advantage](bell-facet-violation.md) | Quantum foundations | Open | Physical coherent-block perturbations and facet geometry |
| [IDP lattice simplex unimodality](idp-simplex-unimodality.md) | Discrete geometry | Open | Zero-sum codes, residue enumerators, structural decompositions |

## Additional checked investigations

These are existing citable results with precise scopes, retained in the full catalogue rather than featured on the front page. They are **not** being reclassified as open or deleted.

| Investigation | Scope and status |
| --- | --- |
| [Hegarty–Ognissanti dilate stability](../catalogue/hegarty-ognissanti-dilates.md) | The uniform positive dilate bound is proved; the stability implication uses the published asymptotic result as an explicit premise. [Paper](../papers/hegarty-ognissanti-dilates/paper.pdf). |
| [Fractional planar vertex-arboricity](../catalogue/fractional-planar-arboricity-sharp.md) | Full counterexample and sharp bipartite planar supremum; a completed specialist result, not an open notebook. [Paper](../papers/fractional-planar-arboricity-sharp/paper.pdf). |

The [complete catalogue](../results-index.md) preserves all existing checked results, including scoped progress, prior-work formalizations and full resolutions.

## How to read these notebooks

- **Working argument / proof sketch:** mathematical reasoning recorded for further scrutiny. It is not automatically formalized, externally reviewed or a new theorem in the literature.
- **Locally Lean-checked:** the explicitly identified partial statement passed local kernel checking. This does not prove the entire open problem or imply Palomar acceptance. Reproducibility artifacts are linked when available.
- **Exact computation:** a finite check or explicit witness, not a general proof unless the original universal claim is refuted by that witness.
- **Failed approach / open gap:** a documented obstruction or unproved step; neither is counted as a solution.

Each page identifies its source, exact target, and current scope. Updates should be dated and preserve earlier arguments or corrections. If a full proof is obtained, it will receive an exact original-statement and prior-work audit, independent verification, a polished manuscript and, where appropriate, a registry entry. Unfinished work remains here. No partial progress is counted as a solved problem.

## Research ethics

Record source and statement credits; distinguish machine-checked claims from informal arguments; cite exact commit hashes when referring to a specific version; correct mistakes transparently. Limit external author outreach to exceptional, well-supported results with meaningful mathematical content. AI assistance is disclosed.

[Return to Conjecture Lab](../README.md)
