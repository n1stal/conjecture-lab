# Linear stability for the union-closed size problem at every cardinality

Private math-first manuscript: manuscript/paper.pdf.
Main theorem formally verified in Lean 4.36.0. Fresh isolated source replay rebuilt the entire 33-module project import closure against the pinned standard packages, with all 33 object hashes byte-identical to the strict staged build. Endpoint: UCSizeStability.all_cardinality_linear_stability, standard three axioms only.

The formal theorem concerns actual finite union-closed families. It supplies a same-ground, same-size literal canonical minimizer with global minimum weight versus arbitrary finite-ground competitors, and a dimension-independent bound on actual symmetric difference by exact weight excess. The hereditary edge stability proof is reconstructed locally. The paper's sharpness example and dense pure-cube criterion/corollary have mathematical proofs only, not separate verified endpoints. Frankl's full half-frequency conjecture remains open.

To replay from source, prepare the exact Lean 4.36.0 executable and pinned built Lake package libraries listed in source/MANIFEST.json. On Linux with adequate RAM, run:

    cd source
    sha256sum -c SHA256SUMS
    python3 replay.py --lean /path/to/lean --packages /path/to/.lake/packages --out /new/empty/replay-output

No previous project .oleans or optimizer is needed. The archived exact staged source bundle is preserved unchanged in source-staged-exact.tar.gz. Fresh proof logs and per-module receipts are in fresh-replay/. VERIFICATION.json summarizes the actual final result. The independent staged audit is in audit/. The proof makes no assumption of external edge-stability or numerical approximation. This package is private pending author approval, not a publication or claim of priority.
