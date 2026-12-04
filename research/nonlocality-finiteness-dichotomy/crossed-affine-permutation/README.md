# Exact finite simulation of permutation boxes: crossed affine sufficiency and a two-input classification

Research source and paper, 4 December 2026. AI-assisted work under Jaime
Nistal's Conjecture Lab. This is one grouped companion, not a set of
separate open-problem filings.

## Exact results
1. Every affine uniform permutation table on a finite abelian alphabet
   of order dividing a power of q has an exact fixed-finite crossed
   mod-q realization (CrossedAffine.affine_finite_crossed).
2. Every uniform permutation table whose normalized monodromy group has
   order dividing a power of q has a fixed-finite exact crossed
   realization, irrespective of solvability. Original local gauges
   and full joint probabilities are included
   (CrossedAffine.smooth_group_crossed).
3. For every original two-input uniform permutation table and ordinary
   binary PR resources, with arbitrary separate adaptive local orders,
   finite exact realization exists iff the gcd of the actual cycle
   lengths of its normalized 11 permutation is a power of two
   (FixedPermutation.finite_two_input_exact_iff). The upper construction
   is an actual finite no-repeat labelled local decision tree. The
   lower applies even to arbitrary ordinary random seeds selecting
   finite preselected budgets of unbounded size
   (FixedPermutation.arbitrary_seed_finite_necessary,
   exact_arbitrary_seed_requires_dyadic_gcd).
4. Previous same predetermined common-order classification and exact
   optimal expected modular conversion are included as the mathematical
   and formal dependencies of the grouped structural result.

No classification for arbitrary crossed tables with more than two
external inputs, no unrestricted two-PR qubit simulation claim,
no historical-priority guarantee. All source scope is detailed in
PROOF.md and the seven-page typeset paper.

## Reproducibility
Lean leanprover/lean4:v4.36.0, Mathlib exact commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All dependency revisions are
pinned in lake-manifest.json. This release contains 47 source
modules and no compiled project artifacts.

Fresh isolated source-only check (all 47 modules, warningAsError=true,
one serial process, clean project directory) passed. Every reported
theorem has only the three standard axioms propext,
Classical.choice, Quot.sound. Exact STRICT-REPLAY.log, source
hashes and module order are supplied.

To replay with the pinned toolchain installed:
1. Verify sha256sum -c SHA256SUMS.
2. Materialize the exact pinned dependencies (use lake exe cache get
   after Lake materialization).
3. Run ./replay-portable.sh to check all modules in the exact order.

The independent audit file records actual model and source/priority
review. The mathematical paper and source do not purport to be a
peer-reviewed external acceptance.
