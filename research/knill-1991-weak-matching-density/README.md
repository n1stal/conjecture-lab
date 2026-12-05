# Counterexamples to Knill's weak matching and poset-density questions

**Jaime Nistal, December 2026.** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal statement and scope](STATEMENTS.md) · [Credit and disclosure](CREDITS.md).

Knill's universal questions in his 1991 dissertation Sections 4.2 and 4.8 have negative answers. The weak downward matching question fails for rank-three uniform matroid lattices and fixed finite star source posets. The P-density property itself fails on one fixed 29-element finite lattice for every complete two-layer poset with at least 50 elements in each layer. This does not refute the ordinary union-closed sets conjecture, the one-element source-poset case.

Run python3 verify.py --audit-only for distribution/receipt integrity without invoking Lean. For a full replay, start from a clean extraction with the pinned elan toolchain and Lake dependencies (lake update and lake exe cache get); run python3 verify.py or use --packages /path/to/.lake/packages --lean /path/to/lean. The portable wrapper is separate from the original source and archived replay logs; no new proof compilation has been claimed during packaging. See ARCHIVED-REPLAY-MANIFEST.json, fresh-logs/, staged-logs/, BUILD-RECORDS.tsv and FINAL-AXIOMS.txt. No local project objects are included.

This is a research manuscript and proof-assistant artifact, not human peer review or certification of priority.
