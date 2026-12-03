# Frankl trace-entropy and rank-profile constraint (research notebook)

Complete finite-set results are in `GeoRankProfileWF.lean`, `GeoTraceWF.lean`, `GeoTraceEntropyWF.lean`, and `GeoRankCertificateWF.lean`. The theorem transfers any valid universal abundance bound c; it does **not** establish c=1/2. PROOF.md includes the formal statement scope and direct mathematical concentration consequence.

Replay with Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lake update
    lake exe cache get
    lake env sh replay.sh

Or supply pinned installed Lean and Mathlib library paths via LEAN and LEAN_PATH. Script compiles every local source in a fresh temporary output directory with warnings as errors. No external solvers or numerical assumptions.
