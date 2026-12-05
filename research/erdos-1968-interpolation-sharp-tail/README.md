# The sharp large-level tail of bounded-data Lagrange interpolation

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](../../papers/erdos-1968-interpolation-sharp-tail/paper.pdf) · [LaTeX](../../papers/erdos-1968-interpolation-sharp-tail/paper.tex) · [Exact formal statement](STATEMENTS.md).

We determine the sharp asymptotic order of the historical 1968 Erdős extremal functional E(A): the largest eventual uniform guaranteed real Lebesgue measure of the strict superlevel set |P(x)|>A, over arbitrary distinct n-node rows in [-1,1] and a single real polynomial of degree <n bounded by 1 at its row nodes. Matching bounds are c A^(-1/2) exp(-πA/2) ≤ E(A) ≤ C A^(-1/2) exp(-πA/2) for all sufficiently large A. The exact finite-A value and leading multiplicative constant are not claimed.

An isolated clean replay checked 60 project modules (40 new and 20 previously verified) and 59 pinned official Mathlib dependencies. All four literal endpoints use only Lean's three standard axioms. Independent mathematical, source/semantic and raw/provenance audits passed. No external human peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`.
