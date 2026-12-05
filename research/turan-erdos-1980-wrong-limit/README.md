# Wrong almost-everywhere limits of Lagrange interpolation at dense, equidistributed nodes

Jaime Nistal, with OpenAI Codex assistance. [Paper (PDF)](../../papers/turan-erdos-1980-wrong-limit/paper.pdf) · [LaTeX](../../papers/turan-erdos-1980-wrong-limit/paper.tex) · [Exact formal statement](STATEMENTS.md).

One continuous real f with 1<f<3 on [-1,1], and globally pairwise-distinct interior triangular interpolation nodes, gives vanishing mesh, empirical measures tending weakly to the uniform probability, uniformly bounded actual Lagrange interpolants, and convergence of the full interpolant sequence to zero almost everywhere. Thus the wrong-limit set has full Lebesgue measure. For every array with vanishing mesh and every continuous f, both the wrong-finite-limit set and the set where the error stays bounded away from zero are meagre. The optional Lipschitz construction in the manuscript is math-only.

All ten project modules passed a fresh isolated replay with zero warnings. All four terminal declarations use only the three standard axioms. Independent mathematical, source/semantic and raw record audits passed. Not externally peer reviewed.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) and run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`.
