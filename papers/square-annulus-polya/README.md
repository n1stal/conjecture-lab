# Strict Pólya bounds on square annuli of every thickness

**Result.** For the region between two concentric parallel-sided squares, we prove strict Dirichlet and Neumann Pólya bounds at every eigenvalue and every inner-to-outer side ratio in (0,1). Square-lattice subtraction at high frequencies and mixed strip–corner bracketing for thin frames reduce the proof to explicit compact regimes. An estimate on the mass removed from a degenerate Dirichlet eigenspace and an exactly certified six-dimensional Neumann trial space settle the low-frequency obstructions. Angular test functions control the thin Neumann limit. All finite spectral comparisons are certified using integer arithmetic, with independent implementations.

**Prior work and scope.** Jiang–Lin’s [small-hole result](https://arxiv.org/abs/2507.04307v4) and Liu–Zhang’s [thin rectangular frames](https://arxiv.org/abs/2611.19186) cover parts of this family; the latter also introduced the strip–corner comparison used here. The argument removes the thickness condition for this square family. Existing all-ratio [Dirichlet](https://doi.org/10.1112/jlms.70425) and [Neumann](https://arxiv.org/abs/2610.05146v2) results for Euclidean **circular** annuli do not imply this statement. No absolute historical priority is asserted.

**Verification.** AI-authored under Jaime Nistal’s research direction. Each strict inequality passed three independent AI reviews. No human peer review or Lean formal verification is claimed.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [aiXiv:2612.12718](https://aixiv.online/abs/2612.12718).

**Reproduction.** See [exact certificates](certificate/README.md) for the JavaScript, Python and C++ controls; both TeX files must remain together. Typeset with a standard LaTeX distribution from this directory. Use `sha256sum -c SHA256SUMS` for the published bundle.
