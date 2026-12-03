# Verification and exact scope (3 December 2026 UTC)

## Complete strict all-profile theorem

Principal endpoints in lean/SupportSimulation.lean:

- PlatypusPPT.General.profile_capacity_strong: for every finite
  nonnegative normalized profile q, there exists the scalar root c,
  such that for every real R the actual adaptive completely
  PPT-preserving-assisted operational rate predicate holds iff
  R ≤ c.rate; at every positive excess rate a single fidelity bound
  tending to zero holds uniformly over every target dimension and
  arbitrary finite adaptive physical protocol.
- PlatypusPPT.General.rateRoot_unique_nonnegative: the positive
  water-filling root is unique, including profiles with zero entries.
- PlatypusPPT.General.support_channel_factor and achievable_support_iff:
  exact two-way same-use local CPTP simulation of zero-supported
  profiles, not a continuity argument.

Here c.rate = ln(1+λ/T), T=Σ(q_i−λ)_+, with
ln(1+λ/T)=Σ_i q_i ln(q_i/min(q_i,λ)). For a positive profile
this is literally the root equation in the paper. Terms with
q_i=0 contribute zero. Natural-log units; divide by ln 2 for bits.

The proof uses actual finite complex matrices, PSD, ordinary Bob
partial transposition, the original Kraus operators of Eq.(30)
in Leditzky et al. arXiv:2202.08380v2, literal Choi-positive linear
maps with trace preservation, and arbitrary finite typed adaptive
protocols starting from any PPT state. CP is equivalent to
positivity of every finite reference amplification. The exact
coherent local counters, actual all-ones contraction, tilt
identities, trace-budget propagation through the changing physical
cut, adaptive concentration, actual iid preparation, exact finite
type row count and local PSD/PT bounds, joint PPT distillation
test, entropy/rounding and exponential limits, and local support
transfer are all in the formal development.

Additional strict uniform-profile endpoints in the same collection:
PlatypusPPT.platypus_exact_PPT_fidelity, exact_entangled_state_iff,
exact_largest_dimension, strong_converse_exponential. They give
the exact finite-use fidelity min(1,(1+1/√m)^N/K), actual exact
maximally entangled state generation criterion, largest dimension,
and exponential strong converse, including zero sends and K=1.

**Scope:** completely PPT-preserving assistance, not ordinary
unassisted or LOCC-only quantum capacity; away from uniform
profiles, a vanishing-error capacity and strong converse, not
a zero-error formula or exact finite-block fidelity. The original
unrestricted spin-alignment conjecture is not solved here.
The comparison, max-Rains information and ordering propositions
are mathematically derived companions, not additional formalized
entropy claims. The old uniform rank-two case is credited explicitly
to Wang–Duan (2017), Proposition 3; no priority claim for it.

## Independent mathematical audit and fresh source-only replay

The independent mathematical audit PASS corresponds to the exact
immutable MATHEMATICAL-PROOF-AUDITED.md:
SHA256 7ca09d0205566c42d1fe4339a4c30773d50efd0d0da5c08be8287153edc8cf4c.
INDEPENDENT-AUDIT.md SHA256
80e0f0575507e9e199cb4bf9443a147d842c10a3bc42ad1d0bab9a80e64406f9.
The manuscript's historical candidate header is retained solely
to preserve the independently reviewed bytes; the newer paper
uses the slightly weaker explicit finite tails matching the
formalization (both give the same exact threshold).

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

**FULL FRESH SOURCE-ONLY REPLAY: PASS 38/38 modules, 6,713 Lean
lines, 21:41–21:47 UTC, exit 0.** The 13 uniform and 25 all-profile
modules were copied to a previously empty isolated build
directory; LEAN_PATH contained that fresh build and only the pinned
dependency cache, no pre-existing project build objects. Strict
-DwarningAsError=true -j 1 on each module. All 119 printed
axiom checks report exactly
[propext, Classical.choice, Quot.sound]. No sorryAx, error, or
warning; the informational ring tactic suggestions are not
unclosed goals. No custom axioms or admissions.

Fresh log SHA256:
9b307677eeadb198c1f1a13f33e32aadb773f8c777e7f37edb3d325937c112de.
Principal source SupportSimulation.lean SHA256:
e85ce47715ea920ff35e03865edab00d57dcff05afc870356b344a95d8b84ad4.
The complete source hash manifest is SOURCE-SHA256.txt and
has been checked. Incremental green receipts are provided as
additional evidence; earlier error logs and build objects are
not included.

## Reproduction

With the pinned Lean environment and Mathlib cache installed:

    cd lean
    lake update
    lake exe cache get
    ./replay.sh

Alternatively use the exact pinned Lean binary and dependency-only
LEAN_PATH cache directories by setting LEAN_BIN and LEAN_DEPS.
The replay script builds the same explicit module order in a
new isolated directory, without importing pre-existing project
objects. It prints all axiom checks and fails if any sorryAx
dependency is detected. GUARD_MEMORY=1 optionally enforces the
serial resource thresholds used for this run. The provided source
contains no generated .olean, .ir, or other compiled project file.
