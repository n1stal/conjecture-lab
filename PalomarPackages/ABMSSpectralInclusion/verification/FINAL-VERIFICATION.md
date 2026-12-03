# Final exact source verification (3 December 2026)

This is one complete result: the explicitly pending spectral inclusion
NEGFS_{(k−1)/2} ⊆ PREDFS_k of Abellanet-Vidal, Müller-Rigat, Rico and
Sanpera, Quantum (2026), §5.4 p13, is false in every nontrivial parameter
range 2≤k<m≤n. Strict all-global-unitary negativity, full-rank
counterexamples and the no-positive-dimension-free-cap theorem are
strengthenings of that same result, not separate filing counts.

## Exact Lean source closure

- Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9);
  Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with pinned manifest.
- All seven proof/interface modules in BUILD_ORDER.txt and Solution
  strictly compiled from fresh project outputs and the pinned canonical
  dependency library. No warning or error, no reused project artifacts.
- [Fresh full replay](fresh-full-source-replay-20261203.log).
- Exactly nine Lean files total, all with module headers. No proof
  placeholders or further axioms outside the intentionally independent
  Challenge.
- The four selected theorem endpoints all depend on exactly the standard
  three axioms propext, Classical.choice and Quot.sound:

  1. AbsoluteNegativity.spectral_inclusion_false_every_dim
  2. AbsoluteNegativity.full_rank_spectral_counterexample
  3. AbsoluteNegativity.state_absolute_negativity_strict
  4. AbsoluteNegativity.no_positive_dimension_free_cap

- The supporting theorem AbsoluteNegativity.traceNorm_positive_root
  constructs the actual positive square root of H†H on the Hermitian
  partial transpose and proves its trace is the absolute eigenvalue sum.
  The reduction, partial transpose, partial trace, normalized PSD and
  positive definite state and the full Mathlib complex unitary group are
  literal physical definitions, not a finite numerical proxy.

## Independent challenge and standard structural comparison

The exact NegStatement.lean definition block is byte-identical to the
prefix of Challenge.lean. Challenge imports only the pinned canonical
Mathlib libraries, and its independent compilation has exactly four
intentional theorem-placeholder warnings:
[Challenge receipt](challenge-20261203.log).

The pinned leanexport exported all four targets and standard primitives
from the independent Challenge and fresh Solution. Digests:
[export receipt](export-digests-20261203.txt).
The standard lake comparator structural/axiom stage advanced to both
kernel-replay invocations without any structural, definition or axiom
mismatch. The isolated kernels could not start locally because the
bubblewrap sandbox could not create a loopback NETLINK_ROUTE socket
(Operation not permitted). The intact
[comparator receipt](structural-comparator-local-20261203.log) records
exit 1. No sandbox was disabled. This is not a completed hosted
multi-kernel acceptance; official mechanical verification remains pending.

## Mathematical review and prior art

Exact audited mathematical source:
PROOF-MATHEMATICAL.md SHA256
b4ccf03660dae018366b59f4c46c840600365b35117f6ff48b0022d69ba54e29.
This is the original dated proof draft; its preliminary status label
is superseded by this final verification receipt.

Independent mathematical AI review:
INDEPENDENT-SPIN-AUDIT-20261203.md SHA256
9b99b7cdab69cb692f73565cf2adaee6796c06ac2d20d8da5827292ad40012cf.
It checked the exact published global-unitary quantifier and no-attainment
sublevel semantics, the actual physical proof, full-rank and dimension-free
strengthenings, and the distinction from the prior ordinary refutation.

The Omega Institute's earlier result addresses only the ordinary
non-spectral inclusion; its explicit scope statement leaves the spectral
case open. It is credited in PRIOR-ART.md, paper, and formalization.yaml.
No author contact, human peer review, exhaustive novelty or Palomar
registration is claimed.

The mathematical paper is four pages, generated from its included LaTeX
source with no unresolved references or overfull-box warnings, and all
four rendered pages were visually inspected. SHA256SUMS records every
file; only source, paper and verification records are distributed.
