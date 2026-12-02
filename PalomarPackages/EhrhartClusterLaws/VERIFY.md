# Verification

**Toolchain.** Lean 4.36.0; Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean's kernel reports:

```
'BraunQuestion.braun_question_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A fresh independent build compiled all **66** transitive mathematical dependencies of the selected statement, without any prebuilt project modules and with warnings treated as errors. It then compiled `Solution`, the distinct `Challenge`, and both AST probes. The raw expression dumps from the probes were **byte-identical**, SHA-256 `68caab8bd96b3984dfa7ced4d73012258818e7a1100c5ede40eccc3a27335b2e` (407,985 bytes). They compare the selected statement, definitions and the model constructor type; they do not compare the solution proof with the intentional challenge placeholder.

The sole `sorry` in the package is the expected placeholder at the end of `Challenge.lean`. It is not in the solution import graph. The selected proof does not depend on `sorryAx`, native decision axioms, an external theorem oracle, or a separately assumed Ehrhart identity. Local `set_option` lines for cosmetic Lean linters do not affect kernel checking. This is a local independent replay, not an external Palomar acceptance or human peer review.

## Reproduce

With Elan, Git, and the pinned Lean/Mathlib toolchain:

```sh
lake exe cache get
lake build Solution Challenge
python3 verify.py
```

The Python verifier uses the configured `lake env` for Lean and dependencies, excludes this project's own compiled outputs, compiles every needed project source to a fresh temporary directory, prints the selected axiom audit and compares the probes. The expected sole Challenge placeholder warning is allowed only for `Challenge.lean`. The usual Palomar entry point is `comparator.json`.

## Reading the files

- `Challenge.lean`: independent source specification, importing only Mathlib. `Solution.lean`: selected proved declaration. `BraunAlignment.lean` checks the formula and explicit rounding prescription against the independent definitions.
- `MaxSimplexCube`, `FullDimSimplex`, `NormalizeCloud`, `NormalizedFrame`, `TranslatePolytope`: normalization and translation for arbitrary actual lattice polytopes.
- `DualLimit`, `LatticeHaarLimit`, `MixedTorusChart`, `MixedGridLaw`, `ExtractFrame`: character stabilization, Haar limit and integral/continuous splitting.
- `ExtractClouds`, `ExtractLayers`, `MovingMixedHull`, `WholeSectionLimit`, `ModeledCounts`, `ModeledCoefficients`: fixed support, changing sections and convergence of normalized counts.
- `ConstructiveLaws`, `IntegerPolytope`, `PhysicalRealization`: explicit rounded lattice polytopes and convergence in the other direction.
- `FiniteBounded`, `Accumulation`: finite bounded-volume laws and equivalence with Euclidean accumulation; `Classification`: joins both directions.

No build products, private submission information or credentials are included. `SHA256SUMS` lists the release source and supporting file digests.
