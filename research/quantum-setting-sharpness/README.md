# The bipartite Bell setting cutoff is quantum-sharp

Jaime Nistal, 3 December 2026.

**Theorem (strict Lean):** for every finite X,A,B>=2, with
K=A^X-X(A-1), there is a genuine finite-dimensional tensor-product
projective quantum behaviour on the ordinary raw joint probability
tables of the (X,K,A,B) scenario which is nonlocal in full, yet local
after any one Bob setting is deleted and on every proper subset.

This answers the exact open quantum-sharpness question following
Theorem 1 and in Section 11 of
[Cruzeiro--Gisin, arXiv:2611.37893v1](https://arxiv.org/html/2611.37893v1).
Their upper cutoff and maximal-facet constructions are prior work.
The new proof uses an actual two-qubit double-tie violation and
a simultaneous finite positive local decomposition of all deleted
projections after mixing with tight deterministic flags.
No relaxation, numerical optimizer, approximate proof, or
unverified affine-hull inference is used.

- Complete paper: [PDF](paper/paper.pdf), [LaTeX](paper/paper.tex).
- Original mathematical proof and dated independent conceptual audits
  are included. The final paper uses the equivalent direct raw-table
  span proof which was formalized.
- Exact endpoint: [SettingSolution.lean](lean/SettingSolution.lean),
  theorem `SettingSharp.quantum_cutoff_sharp`.
- Fresh isolated 12/12 module replay: [log](verification/fresh-replay.log).
  Lean kernel reports only propext, Classical.choice, Quot.sound.
- Lean endpoint source SHA-256:
  `02ae3b182fdda71fc58fda81ce5410d1e152c6a9e67864d4cbee0c7774c71a8b`.
- [Original source and bounded priority audit](SOURCE-PRIORITY.md).

## Reproduce the proof

The exact checked source uses Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan/Lake
installed, initialize the package from this directory:

    lake update
    lake exe cache get
    ./replay.sh

The manifest pins the dependency graph. The script verifies the
Mathlib revision and each source hash, then checks the twelve modules
serially using the same strict warnings-as-errors and 1.4-GiB Lean
memory limit as the successful fresh replay. Set `LEAN_MEM_MB` if
your machine requires a different cap. The proof itself does not
depend on compiled outputs shipped in this archive.

The local and quantum definitions are literal: finite hidden-variable
nonnegative normalized deterministic probability mixtures and
normalized pure finite real tensor states with grouped orthonormal
projective bases (a special case of ordinary complex quantum models).
Unused Bob labels are represented by zero projectors. We do not
assert that all reported outcome probabilities are strictly positive.

The proof search, formalization and manuscript preparation used
substantial OpenAI Codex assistance. No human peer review or author
endorsement is asserted. No claim is made about the unresolved
general Gill lower-gap conjecture.
