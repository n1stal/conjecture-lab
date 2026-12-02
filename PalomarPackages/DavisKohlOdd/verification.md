# Verification

- Lean 4.36.0 and pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All twelve supporting modules and Solution rebuilt from source in a separate package directory with `-DwarningAsError=true`, with no warnings or unproved placeholders. Selected theorem depends only on propext, Classical.choice, Quot.sound.
- Challenge has no local imports; it has exactly one intentional placeholder theorem.
- Raw comparator AST audit of selected theorem levels/type and nineteen source facing definitions' levels/type/value was byte-identical in Challenge and Solution. SHA256 of both dumps: ad3ed961a145951721e5a7c608c64f71591b5c24f45188ea0a67e38003192f3d.
- Source-facing models count actual lattice points in the scaled convex hull of all stable-set indicator vectors of the cycle complement. The generator classification, equivalence to the recurrence model, counting bijections, and formal power-series identity are all proved. The even-cycle case already proved in the original source is not claimed as a new Lean result.
