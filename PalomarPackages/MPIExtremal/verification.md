# Verification and source fidelity

- Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All 16 supporting modules and Solution.lean rebuilt in dependency order with lean -DwarningAsError=true. No placeholders or warnings. All three selected theorems have only propext, Classical.choice, Quot.sound.
- Challenge has no local imports and exactly three intentional placeholder targets. All Lean package files use the module system.
- Raw AST comparison: all three theorem universe parameters and types, and all 14 model declarations' universe parameters, types and values, byte-identical under separate Challenge and Solution elaboration (only diagnostic prefixes normalized). Both dumps SHA-256: 94249961f09a7f4e86f2d8f25223459dee6f948a5152a66af883069d54e758e2.
- Original finite and asymptotic statements checked directly against Section 7, Conjectures 12(b), 13(a), and 13(b) in the 2018 published author copy (DOI 10.1007/s11083-017-9439-y) and arXiv:1603.02901. Exact comparable thresholds and density criterion used. No claim about 12(a) as printed.
- Prior-art searches on Dec 2, 2026 included exact author/title/conjecture, Fishburn–Trotter 1992, Bochkov–Petrov 2021, and Chan–Pak 2024 survey. No earlier general proof found, not a guarantee of novelty.
