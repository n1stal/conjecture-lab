# Verification record (December 2, 2026)

- Lean 4.36.0; Mathlib git commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Compiled all **178** Lean modules, including two raw-expression probes. The project-output directory began empty; the only additional Lean search paths were pinned external dependencies. Proof modules used warnings as errors, with five style-only linters disabled. The standalone challenge contains one intentional statement placeholder and is never imported by the solution.
- Selected theorem, independently audited transitive axioms: `'DouaiProblem.douai_conjecture_3_12_1' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The raw-expression dumps are identical byte-for-byte for the six mathematical definitions (`ReflexiveData`, `L`, `Numerator`, `excess`, `inDimension`, `leastExcess`: types **and** bodies) and the target theorem type. SHA-256 `965d2eed098118d6f7f1f7620476f55eb406693fd066e7b7f224dd1cb0297363`, 111,021 bytes each.
- The selected statement asserts weak monotonicity of the **actual least excess in every positive dimension**, that each least value is attained, and that each is a positive rational. No finite-dimensional classifier, unproved numerical constant, volume bound or excluded exceptional case is a hypothesis.
- In the solver, [MonotoneActual.lean](MonotoneActual.lean) proves monotonicity; [MonotoneComplete.lean](MonotoneComplete.lean) includes unconditional rational attainment. The proof does not introduce any axiom or oracle. `SHA256SUMS` contains the hashes of every file except itself. See [README.md](README.md) for reproduction.
- An author-run kernel check is not human peer review or registry acceptance.
