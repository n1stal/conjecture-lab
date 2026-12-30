# Sharp stability of section-cone data for symmetric convex bodies

**Result.** For an origin-symmetric convex body in dimension n≥3 in covariance-isotropic position, a relative Lp error from constant maximal section-cone volume controls its Banach–Mazur distance from the ball minus one with power 2p/(2p+n−1), and linearly when p is infinity. Two successive averages over thickened equators give the uniform local inverse bound, starting from the Alfonseca–Nazarov–Ryabogin–Yaskin contraction lemma. Symmetric spikes show optimality even after refitting the ellipsoid. A global corollary uses Shao’s exact rigidity theorem; the local argument does not.

**Prior work and scope.** This is stability, not a solution of the original rigidity question. [Busemann–Petty, Problem 5](https://doi.org/10.7146/math.scand.a-10457); [Alfonseca–Nazarov–Ryabogin–Yaskin, Lemma 3 and Sections 8–9](https://arxiv.org/abs/2101.08384v1); [Shao, Theorems 1.1–1.2 and Section 21.3](https://arxiv.org/abs/2612.41854v1). The p ≤ 2 range already follows readily from ANRY plus elementary convex geometry. Shao's explicit n ≥ 6 estimate has a different norm, constant and neighborhood. The proof here for large p uses two thickened equators accommodating variable support normals.

**Verification.** AI-authored under Jaime Nistal’s research direction. Three independent AI reviews examined the stated result. No human peer review or Lean formal verification is claimed.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex).

**Reproduction.** Run `python3 verify.py` and compare stdout to `checks.json`. Typeset with a standard LaTeX distribution from this directory. Use `sha256sum -c SHA256SUMS` for the published bundle.
