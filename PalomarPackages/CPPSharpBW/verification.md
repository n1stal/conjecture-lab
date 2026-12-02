# Verification and source fidelity

- Lean 4.36.0, Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All ten supporting modules and Solution.lean rebuilt in dependency order from the standalone package directory with lean -DwarningAsError=true and without the original research-directory import path. No warnings or placeholders; the selected theorem only depends on propext, Classical.choice, Quot.sound.
- Challenge.lean has no local imports and one intentional placeholder theorem; all package Lean files use the module system.
- Raw AST comparison: universe levels and types of the selected theorem and all five model definitions (maps, omega, principalSize, maxVertices, nonmaxVertices), plus the values of those model definitions, byte-identical under independent elaborations. Diagnostic prefixes alone were normalized. Both dumps SHA-256: b826353220d7b7d06b454b598ee93821755eea0ab2fa820e538c0eecc98e7ff3.
- Primary source: Chan–Pak–Panova, Effective poset inequalities, SIAM J. Discrete Math. 37 (2023), 1842–1880, https://doi.org/10.1137/22M1532317, arXiv:2205.02798v3 §4.6, Theorem 4.13, displayed inequality (4.16), and immediately following unconditional-proof question. Counts, upper cones, maximal and nonmaximal vertices have literal definitions; positive integer statement is proved without Kahn–Saks, and the harmless t=0 boundary is also proved.
- Prior-art search on December 2, 2026 included the exact authors/title/equation and later Chan–Pak survey Theorem 6.7. No prior unconditional proof found; no human peer review claimed.
