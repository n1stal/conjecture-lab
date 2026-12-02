# Verification and source fidelity

- Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Strict compile: `lean -DwarningAsError=true -o ZigzagProof.olean ZigzagProof.lean` and `lean -DwarningAsError=true -o Solution.olean Solution.lean` both passed.
- Challenge.lean elaborates independently using only Mathlib, with exactly two intentional theorem placeholders and no definition placeholders.
- Both Solution theorem axioms are exactly [propext, Classical.choice, Quot.sound].
- Independent Lean AST probes compared both theorem types and universe parameters, plus the type, universe parameters, and definition value of all eleven shared model definitions. Their normalized dumps (only normalized file/line diagnostic prefixes) are byte-identical. SHA-256: 0e152f568ba253a2dbf6b36d9b579fb89bf2e0bb0556dc361814e758eeedcfa0.
- Source fidelity: exact original profile is n−1 distinct positive distances with each multiplicity 1,…,n−1 occurring once. Injective finite indexing and oriented pairs count each unordered pair once. The source's Figure 3 equal-step families are defined explicitly; the last permitted class is broader than the short unit arc, so its disproof suffices. The internal geometric exclusion is broader still (any affine line or circle plus arbitrary point).
- Latest v5 paper still poses first question; prior #958 registered formalization is arc+center, already credited. No matching prior answer to strengthened 5.2 found in indexed literature or GitHub code/PR searches. No human endorsement claimed.
