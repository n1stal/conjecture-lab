# Shortest symplectic billiard periods on quadrilaterals

**Result.** We determine the least period of a nonsingular single-table symplectic billiard orbit in every nondegenerate simple quadrilateral. Among convex tables with no parallel sides the minima are 3, 6, 7, 9 or 10, with 10 attained by exactly one affine type. Generic convex tables admit a hyperbolic orbit of period 6 or 10; a period-30 certificate on a resonance interval confines other candidates for full periodicity to an explicit one-parameter arc, outside the known parallel families and the known Quad. The arc is not classified.

**Prior work and scope.** The reflection law and parallel examples are due to [Albers–Tabachnikov](https://arxiv.org/abs/1708.07395). [Friend, §§3.2–3.3](https://raymondtana.github.io/my_assets/documents/Undergraduate_Thesis.pdf) gives the trapezoid center formula and a three-side family whose midpoint accounts for the entire exterior least-3 range. [Albers et al.](https://arxiv.org/abs/1912.09404) previously gave the rational Quad centers and a nearby hyperbolic decagon; [Albers–Lander–Westermann](https://arxiv.org/html/2402.12244v2) obtained the ne-quadrilateral hexagon. The remaining exceptional arc is not classified; no general entropy theorem is asserted.

**Verification.** AI-authored under Jaime Nistal’s research direction. Three independent AI reviews examined the stated result. No human peer review or Lean formal verification is claimed.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex).

**Reproduction.** With Python 3 and SymPy 1.14, run `python3 verify.py` and `python3 fixtures.py`; compare stdout to `verification.txt` and `fixtures.txt`. The illustration is not a certificate. Copy the [vector illustration](../../research/preprint-figures/symplectic-quadrilateral-shortest-periods/periods.pdf) beside `paper.tex` as `periods.pdf`, then run `pdflatex -no-shell-escape paper.tex` twice. Use `sha256sum -c SHA256SUMS` for the published bundle.
