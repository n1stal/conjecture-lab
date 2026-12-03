# Formalization map and replay

This package proves an exact arbitrary-size subsingleton-noise result, not the whole original spin alignment conjecture. Every result concerns actual finite-dimensional complex quantum density matrices.

## Main theorem declarations

- `SpinEntropy.singleton_white` (SingletonMixed.lean): white one-erasure entropy lower bound for arbitrary mixed retained states.
- `SpinEntropy.singleton_biased` (SingletonBiased.lean): arbitrary diagonal qubit noise and optional unrestricted no-erasure branch.
- `SpinEntropy.singleton_general` (SingletonGeneral.lean): arbitrary complex qubit density Q of trace one, with its actual smaller eigenvalue obtained from the Mathlib spectral theorem.
- `SpinEntropy.singleton_biased_attained` (AlignmentAttainment.lean): the common aligned top-eigenvector product states have exactly the stated entropy.
- `SpinEntropy.singleton_general_attained` (GeneralAttainment.lean): existence of such exact optimizers for arbitrary Q, by actual tensor-unitary covariance.

The original parameter n is unrestricted; `RestBits i` is the Boolean tensor-product basis on all qubits except i. `RetStates` consists of arbitrary complex matrices on each such basis tensor a common finite spectator. Their PSD and trace-one conditions are hypotheses, and no consistency between the different retained programs is imposed. `liftPort` places Q on the actual selected qubit and τ on all other factors, with Kronecker multiplication and reindexing proved literally. `S` is the sum of −λ log λ over real eigenvalues of the Hermitian matrix; it is independent of the spectral resolution.

## Supporting proof layers

- Spectral, Variational, RelEntropy: basis-independent spectral function, variational proof of finite-dimensional relative entropy joint convexity for positive-definite matrices via an elementary one-dimensional log curve. The proof invokes no unverified relative-entropy theorem.
- TwirlEntropy, ConcaveEntropy, GramEntropy, PairEntropy: singular PSD continuity, exact paired control-unitary mixing inequality, entropy concavity, rectangular Gram nonzero-spectrum identity and orthogonal-pair entropy lower bound.
- TwoBalance, AdaptiveTree, Reflection: simultaneous physical qubit balancing for two arbitrary amplitude arrays, a self-opposite adaptive orthonormal product measurement with exactly fair paths, and actual block-unitary reflections.
- SingletonModel, SingletonLabel, SingletonTwirl: exact physical amplitude density, conditional Gram decomposition, antipodal orthogonal label pair, dephasing by the fresh sign at the latest differing site, white inequality.
- SingletonMixed: independent finite spectral decompositions and product-law marginals for all mixed programs.
- EntropyAdditionStep, EntropyAddition, WhitePlusEmpty: sharp integral-free matrix entropy addition lower bound via regularized relative entropy and finite equal-step limits; biased/empty reduction.
- PhysicalLift, SingletonBiased, TensorUnitary, SingletonGeneral, AlignmentAttainment, GeneralAttainment: actual physical tensor products, eigenvalue cap, arbitrary noise covariance and aligned attainment.

## Replay (from sources)

Pinned Lean 4.36.0; Mathlib git revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a normal Lean workspace:

    lake update
    lake exe cache get
    ./replay.sh /tmp/spin-singleton-replay

Use a fresh output directory; the replay script invokes Lean with `warningAsError=true`, compiling each module in the order in MODULES.txt. It refuses an existing project .olean output directory. You can also use an existing pinned Lean binary and dependency-only object paths, without network or source modification:

    LEAN_BIN=/path/to/lean LEAN_DEP_PATH=/path/to/dependency/oleans ./replay.sh /tmp/spin-singleton-replay

No project object files are included in this archive. The final SpinSingleton module prints the kernel dependency axioms for all central theorem declarations. Expected set is exactly `propext`, `Classical.choice`, `Quot.sound` only. An independent fresh replay of all 24 source modules passed with warnings as errors and only the standard three axioms. See SOURCE-AUDIT.md and PROOF-SINGLETON.md for attribution and mathematical scope.
