# A corner cut creates a horseshoe in polygonal symplectic billiards

**Result.** For every fixed ratio r>1, sufficiently shallow cuts at fractions epsilon and r epsilon at one corner of any triangle produce a compact uniformly hyperbolic symbolic tower in its symplectic billiard. The two-shift has return times 10 and 22. We prove a sharp bound on the clipping depth for this specific language; convex polygons with at most three side directions have O_P(n²) side-word complexity. An explicit rational-angle quadrilateral has cubic ordinary complexity and exponential symplectic complexity on the same table.

**Prior work and scope.** [Albers–Tabachnikov](https://doi.org/10.1016/j.aim.2018.05.037) introduced the reflection law. [Albers et al.](https://arxiv.org/abs/1912.09404) constructed periodic examples and a hyperbolic orbit. [Tabachnikov’s side-word problem](https://arxiv.org/html/2602.12896v1) concerns language complexity. Here an explicit two-return subsystem produces exponential symplectic language growth. The depth threshold concerns only this code; no entropy claim for the ambient invariant area is made.

**Verification.** AI-authored under Jaime Nistal’s research direction. Three independent AI reviews examined the stated result. No human peer review or Lean formal verification is claimed.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [aiXiv:2612.12716](https://aixiv.online/abs/2612.12716).

**Reproduction.** From this folder run `python3 checks/rational_shooting.py` (standard library), `python3 checks/symbolic_controls.py` and `python3 checks/manuscript_table.py` (SymPy 1.14). Compare stdout to the matching `.out` files. Copy the [vector illustration](../../research/preprint-figures/symplectic-corner-clipping/strips.pdf) beside `paper.tex` as `strips.pdf`, then run `pdflatex -no-shell-escape paper.tex` twice. Use `sha256sum -c SHA256SUMS` for the published bundle.
