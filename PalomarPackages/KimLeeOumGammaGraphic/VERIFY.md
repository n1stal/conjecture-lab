# Verification

Lean 4.36.0, Mathlib pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Each of the 12 source modules listed in MODULES was rebuilt with warningAsError=true in topological order. The two selected theorem axioms are exactly [propext, Classical.choice, Quot.sound]. The standalone Challenge has only the two intentional theorem placeholders.

Source model comparison: RawChallengeAudit.lean and RawSolutionAudit.lean dump raw constant universe parameters, types and values for all eight observable model definitions and exact selected theorem types. The normalized output (identical probe filename) is byte-for-byte equal, SHA256 9992c344811554424a3f57897f50362920cab39841e317ca5e6f139fa0917e1e.

The mathematical proof and source audit are in PROOF.md and PRIOR_ART.md. The literal allGammaGraphicRepresentable definition covers every finite multigraph, including loops and repeated endpoints, and all twists. The only older mathematical results cited to close the original conjecture are its own Theorems 1.6 and 1.7; these are not hidden assumptions in the checked selected statements. The checked new theorem is exactly the missing power-rank necessity plus a stronger cardinality obstruction.

Run ./verify.sh in this directory with the pinned Lake dependencies. The Challenge and Solution modules are the official comparator targets; permitted axioms are listed in comparator.json.
