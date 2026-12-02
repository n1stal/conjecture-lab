# Fresh source-only verification
2026-12-02 UTC. Independently extracted the complete extension archive into an empty replay directory, checked all 40 SOURCE_SHA256SUMS entries, and compiled each of the 37 proof modules in MODULES sequentially with Lean 4.36.0 and warningAsError=true, using pinned Mathlib. All passed. No locally built proof artifacts were in the source archive. No sorry/admit/axiom/unsafe/native_decide in reachable proof source.
Selected theorem NoAncilla.no_extra_ancilla_polynomial printed exactly:
  [propext, Classical.choice, Quot.sound].
Separately compiled Challenge with warnings allowed for its deliberate statement placeholder, then compiled RawChallengeAudit and RawSolutionAudit against the freshly compiled respective environments, recursively comparing 28 protected declarations. Normalized AST logs matched byte-for-byte, SHA256:
44742ab1c7c98c6fb73cdd8ead8bd6b68cdf6f6c32da7142e20b6ad9ff5d31fb.
Post-replay metadata-only updates add precise prior-art acknowledgements; all source hashes rechecked unchanged. Original source-only proof modules for the clean-ancilla theorem remain identical to the prior canonical release.
