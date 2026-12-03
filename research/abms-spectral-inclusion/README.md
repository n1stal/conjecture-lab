# Absolute negativity does not imply absolute k-reduction

Complete negative answer to the explicitly open spectral containment in
Abellanet-Vidal, Müller-Rigat, Rico and Sanpera,
[Quantum (2026), §5.4, p.13](https://doi.org/10.22331/q-2026-11-06-2260)
([arXiv v4](https://arxiv.org/abs/2604.02420v4)).

For every 2≤k<m≤n, an explicit physical density state has negativity
strictly below (k−1)/2 after **every global unitary**, yet fails the
k-reduction criterion. The counterexample is a uniform mixture of one
Schmidt-rank-(k+1) maximally entangled ray and orthogonal product rays.
The purity is exactly 1/[n(m−k)]. Strictly positive definite
counterexamples also exist in every admissible dimension. For every
fixed k≥1 and every positive, dimension-independent negativity cap,
there are square finite systems where the cap holds on the whole
unitary orbit but k-reduction fails.

- [Full mathematical paper](paper/paper.pdf) ([LaTeX source](paper/paper.tex)).
- [Detailed mathematical proof](PROOF-MATHEMATICAL.md).
- [Exact source/provenance metadata](formalization.yaml).
- [Verification receipts](verification/FINAL-VERIFICATION.md).
- [Independent AI mathematical audit](verification/INDEPENDENT-SPIN-AUDIT-20261203.md).
- [Challenge](Challenge.lean), [Solution](Solution.lean), [comparator](comparator.json).
- [Source build order](BUILD_ORDER.txt), [replay](replay.sh).

This is the **spectral** question, not the prior ordinary non-FS
counterexample by [The Omega Institute](https://www.trureturing.org/research/abellanet-vidal-muller-rigat-rico-sanpera-2026-negativity-reduction-inclusion/),
whose dossier explicitly excluded the global-unitary case.
The actual physical partial transpose, trace norm, partial trace and
global unitary orbit are formalized; no numerical proxy.
The exact k=1 zero-cap implication, reverse containment, and absolute
Schmidt-number characterization are not claimed.

All proof sources use module headers and only the standard three axioms;
the independent Challenge contains four intentional theorem placeholders.
No human peer review or exhaustive priority conclusion is claimed.

Jaime Nistal, with AI-assisted mathematical research and formalization
by OpenAI Codex. Source license Apache-2.0.
