# Verification
Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Selected theorem: QuantumGate.mass_production_limit in Solution.lean.
Only axioms: propext, Classical.choice, Quot.sound.

The exact same mathematical model is repeated in standalone Challenge.lean,
which has one intentionally unproved selected theorem. The recursive structural
audit starts from the selected theorem type, traverses every locally named
constant type and value, includes generated match helpers and recursors, and
prints raw Expr ASTs after replacing only bound-variable labels with an
anonymous name. This does not alter any constants, universe levels, types,
values, binder info, projections or computation. Generated macro-hygiene
binder labels differ between imports, so they are intentionally alpha-normalized.
25 local reachable constants; exact matching digest of the normalized outputs:
41a0ba76907686991df046c9d360935ba87dfc2c75eae4303c27c8e54353ee1a.

The replay enumerates actual solver source dependencies from MODULES. The
standalone challenge is compiled separately with its sole intentional sorry;
the solution doesn't import it. No custom axioms or opaque proof assumptions.
See PRIOR_ART.md for source scope and novelty limitations.

Clean source-only replay (new directory, no original .olean path) completed:
all 31 mathematics modules strict warning-as-error PASS; Challenge has the
single intended warning; both recursive AST tools PASS and all 34 source
SHA-256 entries match. A second independent worker replayed the same frozen
sources and checked all 34 hashes, 31 module proofs, 25 protected declarations,
and source/cost fidelity. See CLEAN-REPLAY.txt.
Source manifest SHA-256:
a1b8eda42493b90a45b1b49709abdcef82eeba68310842ccef43d380170f5c48.
