# Finite versus finite-expected resources for exact bipartite nonlocal simulation

**Status:** complete mathematical manuscript and source-only Lean
verification, fresh independent-build replay 17/17 on 4 December 2026.
Only the standard three Lean axioms (propext, Classical.choice,
Quot.sound) are used by the endpoints. Not peer review or registry
approval. The companion paper is paper.pdf (seven pages), with
editable TeX paper.tex.

## Results

* For every fixed finite family of independent finite-alphabet
  nonsignalling resources, there is a single actual finite quantum
  experiment (Schmidt dimension 2p, (p+1)^2 settings per party,
  p a suitable prime) which no finite preselected budget of those
  resources can simulate exactly, even with ordinary randomness.
  In particular, one explicit dimension-six experiment with sixteen
  settings excludes every finite preselected supply of binary PR boxes.
* Every finite bipartite nonsignalling table, including arbitrary real
  probabilities, has an exact ordinary binary PR-box simulation with no
  communication, synchronized local termination almost surely and finite
  expected resource count. For common denominator d, the count is
  k(|X|+|Y|)4^k/d with k=ceil(log2 d). Finite truncation has uniform error
  at most (1-d/4^k)^R. This polynomial denominator dependence answers the
  explicit approximation resource question after Theorem 2 in Forster
  and Wolf (2011, arXiv:0808.0651v4).

The negative and positive results use different resource notions:
an arbitrary finite preselected supply versus unbounded in advance,
almost-sure finite history-dependent stopping. They are complementary,
not contradictory. No multipartite or uniform qubit-two-PR theorem
is asserted.

## Exact Lean endpoints

* SimplexQuantum.no_finite_quantum_unit (SimplexUniversalNegative.lean):
  general arbitrary-real marginal ring obstruction, actual physical
  PVMs, maximally entangled Born table and all finite deterministic
  and finite convex tree-mixture simulations.
* SimplexQuantum.FixedObstruction.no_ordinary_seed (SeedOrdinary.lean):
  arbitrary integrable ordinary-seed mixtures of finite compatible
  trees, no common finite budget bound.
* SimplexQuantum.fixed_6_PR_obstruction (SimplexPR.lean):
  dimension-six, sixteen-setting explicit corollary.
* ExpectedPR.exact_finite_expected_universality (ExpectedSolution.lean):
  literal arbitrary-real finite NS table, exact output law, synchronized
  flags on all consistent raw transcripts, probability-one termination,
  finite expected resource bounds in every mixture component.
* ExpectedPR.protocol_at_denominator (ExpectedSolution.lean):
  prescribed common-denominator version.
* ExpectedPR.truncation_total_variation and truncation_exp_bound
  (ExpectedUniversal.lean): exact raw permutation protocol truncation.
  Local coarse-graining does not increase total variation, as proved in
  the mathematical paper.

The negative theorem excludes a conservative superset of actual
independent-resource wirings, so its raw inclusion only needs their
ordinary effective NS table and local Alice marginal. RawAdaptiveWiring
proves the actual left marginal from labelled conditional trees;
the manuscript supplies the elementary opposite-order joint
product-law identity (hence both NS marginals).

The exact source list is MODULES-COMBINED.txt, with each source SHA
listed in SOURCE-SHA256.txt. The paper's geometry is credited to
Harding, Jager and Smith (2005, DOI 10.1007/s10773-005-3981-x);
the finite-type ring lemma is prior Dupuis et al. (2007).
Ciardo (2026) is a distinct recent modular pseudo-telepathy
application. The rational permutation lift is prior Forster--Wolf
Lemma 5, and prior exact finite-expected two-input modular conversion
is Bodor--Kálmán--Koniorczyk (2022). Priority assessment is bounded,
not an exhaustive historical claim.

## Reproduce

Use the pinned Lean toolchain and lake manifest.

1. Do not update the pin; retain the committed lake manifest.
2. Fetch the pinned dependency cache via "lake exe cache get" in a
   fresh checkout (or build the dependencies from the manifest).
3. "./replay-portable.sh" compiles the exact 17 source modules in order,
   with one Lean process at a time and warning-as-error.
4. "sha256sum -c SOURCE-SHA256.txt" verifies source identity.
5. STRICT-REPLAY.log is the fresh isolated source-only replay receipt;
   it used no previous project object files. No compiled Lean files are
   included in this release archive.

SIMPLEX-IMPROVEMENT.md and UNIVERSALITY-EXPECTED.md are detailed durable
mathematical notes. PROOF.md is the earlier, larger Paley alternative
mathematical geometry and the shared finite-tree/ring discussion;
its Paley-specific draft formalization is not part of this strict
release or a separate novelty claim. The main proof is paper.pdf.
The independent source review receipts are also included.

The mathematical and formal work was developed with AI research
assistance and independent AI audits; no human referee acceptance is
implied. No external submission or author contact is included here.
