# Frankl frequency propagation (research notebook)

Full strict finite-set theorem: `FranklGeo.frequency_propagation` and `FranklGeo.kth_frequency_bound` in `GeoFrequencyWF.lean`. This is a transfer theorem for any universal abundance lower bound c, **not** a proof that c=1/2 works. See PROOF.md for mathematics, source scope and prior references.

Replay with Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lake update
    lake exe cache get
    lake env sh replay.sh

Or supply a pinned installed Lean and Mathlib library paths via LEAN and LEAN_PATH. The script compiles all local modules in a fresh temporary output directory, warnings as errors. No external solver or computational assumption is used.
