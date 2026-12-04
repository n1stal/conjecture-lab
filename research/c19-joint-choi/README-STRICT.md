# Joint Choi-spectrum collisions in the channel-induced ensemble (C19)

This packet accompanies the mathematical paper. The main theorem is a fully
formalized negative answer to the *residual joint inverse question* in Yu–Kos,
arXiv:2610.31580v1, sections II.2 and VII. For every number of separated local
errors h≥2, there are two actual lists of h full-rank qubit Pauli channels with
all but one site identical, different joint Choi purity and exactly the same
complete limiting Born-weighted conditional qubit-matrix law.

Credit: Jinfu Gu's November 30, 2026 OQM issue #51 already proves exact
identification for retained D≥3 and exhibits/classifies the single-site
rank-four obstruction. Our h=1 construction is a recovery, not a priority
claim. The new strictly checked result is the all-h physically factorized
obstruction. We do not classify all spectra or claim to resolve the
all-rank-three-only joint profiles.

## Verification
- Lean version 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- 23 source modules in dependency order; the final module is `lean-draft/Solution.lean`.
- Main endpoints:
  - `C19.joint_physical_collision_all_h`
  - `C19.fullLocals_born_eq`
- The theorem uses actual complex-matrix channels, complete positivity on all
  finite reference systems, normalized Choi matrices, positive definiteness,
  literal tensor products, unit-mass Born weighting and equality of full Borel
  probability laws. No numerical approximations or surrogate marginals at
  the endpoint.
- Only [propext, Classical.choice, Quot.sound], no sorry/admit or introduced
  axioms. The source replay uses warnings as errors.

For an isolated replay, install the pinned Lean and Mathlib plus transitive
dependencies. Set LEAN to the compiler and MATHLIB_LEAN_PATH to the colon
separated dependency-only library paths. From lean-draft run `./replay.sh`;
the default output folder fresh must be absent or empty. check-one.sh includes
the original cloud resource guard (5.5 GiB start, 4 GiB sustained stop, 2.5 GiB
single process RSS). Logs and source hashes are included.

The mathematical companion hypotheses beyond all-full-rank (mixed profiles),
the reciprocal-symmetric positive result, and the D≥3 sharp inverse stability
theorem are mathematical-only, independently audited but not yet Lean-checked.
See MATHEMATICAL-PROOF.md, BINARY-POSITIVE-AND-MIXED-RANKS.md and
SHARP-STABILITY-20261203.md. The exact limiting law, not raw intensity, finite
copy tomography, or finite-density noise, is the scope.
