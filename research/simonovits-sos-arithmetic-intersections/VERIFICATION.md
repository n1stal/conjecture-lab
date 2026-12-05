# Fresh verification

Every listed module was verified in a fresh project object tree; an existing pinned mathlib cache supplies already-built upstream dependencies. No earlier project object was on the search path. The ledger separately hashes each source and the object the compiler actually wrote. All listed main statements use no axioms beyond propext, Classical.choice and Quot.sound. Differences in object fingerprints across OS/toolchain builds alone need not indicate a change to a source theorem.

211 modules; 14 reported terminal statements. [Receipts](BUILD-RECORDS.tsv), [statements](ENDPOINTS.txt), [compiler output at endpoints](FINAL-AXIOMS.txt). Source files and their archived proof objects were independently fingerprinted; OLean binaries are not shipped.

Pinned Lean 4.36.0 / mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The build is serial on Linux; sampled resource ceilings are enforced by guard.py. The source hash is the portable identity. Check distribution integrity before the build: python3 verify.py --audit-only.
