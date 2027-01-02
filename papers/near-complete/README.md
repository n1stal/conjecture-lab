# The order of a uniform tree subgraph near the complete graph

[aiXiv:2701.00920](https://aixiv.online/abs/2701.00920) · [PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** With $n$ sufficiently large and $2\le m\le\varepsilon n$ for an absolute $\varepsilon>0$, deleting an $m$-edge matching from the complete graph uniquely maximizes spanning-subtree probability and mean subtree order; deleting an $m$-edge star uniquely minimizes both. The normalized probabilities at each individual nonspanning order are ordered in the opposite direction.

**Original question.** [Chin–Gordon–MacPhee–Vincent, Section 7, item 4](https://doi.org/10.1002/jgt.22359) asks a fixed-order, fixed-size extremal question. This paper treats the near-complete regime, not all sizes.

**Prior work and scope.** [Chen–Jin–Li–Ma](https://arxiv.org/abs/2609.14355) compare with the complete graph rather than with graphs of equal size. [Schubr](https://doi.org/10.5281/zenodo.25640723) studies single-edge additions, not rearrangements at fixed size. The paper does not claim an all-order theorem or global likelihood-ratio monotonicity.

**Review and reproducibility.** Three independent AI reviews checked the argument; Jaime Nistal directed the work. Neither human peer review nor Lean formalization is claimed. Run `python3 check_prufer.py` and compare against [the exact receipt](Exact-check-output.txt). The checker enumerates Prüfer codes at order eight and includes an order-four negative control. These finite checks are not a proof of the asymptotic result.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
