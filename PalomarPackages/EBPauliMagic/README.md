# Entanglement-breaking Pauli outputs and the stabilizer polytope

This is the Palomar Challenge/Solution project for the explicit seven-qubit counterexample to Kitzinger–Eisert–Kunjwal, [arXiv:2611.34872v1](https://arxiv.org/html/2611.34872v1), Conjecture 4. A true finite PSD measure-and-prepare Pauli channel has a separable normalized Choi matrix and sends a normalized pure input to a state outside the literal convex hull of pure stabilizer projectors. One witness refutes the universal conjecture. It does not claim minimality of seven qubits.

- `Challenge.lean`: independent 132-line mathematical statement surface with only canonical Mathlib imports and one deliberate statement hole.
- `EBMagic/Statement.lean`: the exact same definition block used by the proof, duplicated intentionally so the Challenge does not import any custom code. `Solution.lean`: matching `EBMagic.palomar_main_result`, proved by the full original-scope physical development in `EBMagic/Proven.lean`.
- `PROOF.md`: human-readable mathematical derivation; `SOURCE-SCOPE.md`: exact formal-to-physical correspondence and prior credit.
- `exact_counterexample.py`: independent integer/rational replay of the seed and strict negative witness numerator, no external libraries.
- `comparator.json`, `formalization.yaml`: selected exact theorem and full provenance/AI disclosure.

The original independently verified manuscript and source are preserved at the [immutable Conjecture Lab commit](https://github.com/n1stal/conjecture-lab/tree/bdc25fbf863c45999e93bc8f60742e3e48ea51e5). This project is a module-system compatibility port of that proof, not a different mathematical result.

## Reproduction

Pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project is intended under `PalomarPackages/EBPauliMagic`, sharing the containing repository's Apache-2.0 root licence. Use `lake update` only if necessary to retrieve the committed pinned graph; `lake build` and `lake comparator --config comparator.json` check the project. The Challenge's one intentional `sorry` is excluded from solution proof-status counts.

For a direct clean source-only check against existing built pinned dependencies, run `LEAN=/path/to/lean LEAN_DEPS_PATH=/path/to/mathlib/.lake/build/lib/lean:/path/to/other/.lake/build/lib/lean ./replay-port.sh` (include all pinned dependency library directories). The script never uses project prebuilt objects. No `.olean` or other build artifact is part of this source package.
