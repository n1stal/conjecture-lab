# Uniform-generator reduction (research notebook)

Complete finite theorem: FranklWeighted.uniform_iff_equigenerated, UniformGeneratingReductionWF.lean. Also uniform_generator_approx and generated_eq_upper_of_surjective. This is an exact reduction, NOT a proof of Frankl's half-frequency statement. The proof and scope are in PROOF.md.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
    lake update
    lake exe cache get
    lake env sh replay.sh
or supply LEAN and LEAN_PATH for the pinned installed versions. All local sources compile to a fresh temporary directory with warnings-as-errors.
