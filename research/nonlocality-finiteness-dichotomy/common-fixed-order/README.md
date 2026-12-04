# Exact interconversion of nonlocal boxes in a common definite causal order

Jaime Nistal, 4 December 2026. Mathematical research and formalization
developed with substantial AI assistance from OpenAI Codex.

## Result and scope

For independently supplied binary-input d_j-boxes, with each d_j≥2, in
one common **predetermined definite order**, the target e-box (e≥2) is
exactly simulable with almost-sure finite local stopping iff e divides
some finite product D_n=∏_{j<n}d_j. Classical shared and private random
tapes can have an arbitrary probability-space law. No finite expected
stopping time is needed for necessity. In particular PR boxes cannot
exactly realize a mod-3 box here. The exact finite deterministic support
error is 0 if e|D_n, else 1/(4D_n); an independent uniform shared additive
coin gives the same true mean-input total variation.

This addresses the common-definite-order interpretation of the explicit
open question in Bodor, Kálmán and Koniorczyk, *Error-free interconversion
of nonlocal boxes*, Phys. Rev. A 106, 012223 (2022), arXiv:2201.09554v2,
§IV p.5 and the definition of different definite query orders in §I p.2.
https://doi.org/10.1103/PhysRevA.106.012223
https://arxiv.org/pdf/2201.09554v2

The theorem does not forbid their exact crossed-order repetition, nor
outcome-dependent label orders that are not the same fixed actual
sequence. The separate three-PR adaptive-query example (math-only here)
uses such a variable order. The paper precisely distinguishes this from
mere absence of opposite local dependency arrows.

Prior work credited: Barrett–Linden–Massar–Pironio–Popescu–Roberts,
PRA71 022101 (2005), product/divisor carries and finite approximation;
Dupuis–Gisin–Hassidim–Méthot–Pilpel, JMP48 082107 (2007), finite
nonuniversality. Bounded priority search is not proof of novelty.

## Strict formal verification

The twelve files in lean/, in MODULES.txt dependency order, passed
Lean 4.36.0 with -DwarningAsError=true, then all twelve passed a fresh
isolated source-only replay. Every staged and fresh .olean SHA-256
agreed exactly. No compiled objects are included in this source archive.
Exact pinned Mathlib revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The receipts/ directory contains source/object/log SHA-256 records and
actual fresh logs. replay-portable.sh gives reproducibility commands;
the separately recorded fresh replay used the already-pinned local
Mathlib dependency cache.

Principal actual endpoints:
- SameOrderBox.same_order_exact_iff (BoxStopped.lean): stable local
  output rules, almost-sure stopping via counted finite cylinders, and
  exact cumulative rational output law.
- SameOrderBox.probability_tapes_same_order_exact_iff
  (BoxTapeExact.lean): arbitrary normalized probability Measure,
  independent uniform finite resource histories, actual finite tape
  probability sums, and cumulative exact law. More general normalized
  outer-measure version randomized_same_order_exact_iff is also checked.
- SameOrderBox.finite_optimal_error, SameOrderBox.outputLaw_TV_lower,
  SameOrderBox.twirledLaw_TV_exact, SameOrderBox.carry_exact_mean_TV:
  literal finite support error/TV/carry statements.
- FiniteBoxPermutation.perfect_dvd_card and
  FiniteBoxPermutation.average_support_error_lower: arbitrary finite
  bijective pairings, not an unrestricted unbounded crossed theorem.

All printed endpoint axiom dependencies are standard Lean logical
axioms only (propext, Classical.choice, Quot.sound).

## Mathematical companions (not additional Lean claims here)

PROOF.md and manuscript/paper.pdf give the complete human-readable
proof. The following stronger mathematical companions have not been
separately checked in this twelve-module package: arbitrary measurable
whole-transcript output without a stopping rule; worst-input
equalization by external shared input flips; exact expected
consecutive-round error interpolation; the physical arbitrary finite
adaptive-label pairing bridge; matched adaptive order; and the 3-PR
output-dependent-order positive construction. Crossed universality and
the Gray optimal expected-cost result are being developed in the grouped
nonlocality project separately. Do not present these mathematical
companions as mechanically verified by this package.

INDEPENDENT-RAW-AUDIT.md records an independent internal mathematical
and source-semantics audit. It is not external peer review. No publication
or registry filing was performed as part of building this archive.
