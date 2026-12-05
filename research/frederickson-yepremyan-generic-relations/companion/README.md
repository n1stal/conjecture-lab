# An elementary square-root bound for prescribed generic relations over finite fields

**Jaime Nistal and Codex (OpenAI), December 2026.** [Mathematical manuscript](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Formal correspondence](STATEMENTS.md) · [Credit and disclosure](CREDITS.md).

A universal square-root cardinal threshold for any prescribed full-support affine relation with one opposite coefficient pair. In characteristic two this covers every sufficiently long affine relation. Over the four-element field it has matching order for each nonconstant full-support affine word of length at least four, not only for the symmetric equations previously treated.

Verify a clean extraction with `python3 verify.py --audit-only`. For a full independent replay, install the pinned Lean toolchain using elan, fetch the exact external dependencies with `lake update` and `lake exe cache get`, then run `python3 verify.py`. The script checks the exact dependency revisions, rebuilds every local proof from source, and verifies all endpoint axiom lists. Offline installations may use `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is required or included. Allow ≥5.5 GiB RAM. See BUILD-RECORDS.tsv, FINAL-AXIOMS.txt, ENDPOINTS.txt and SEAL.txt for exact receipts.

This is a research manuscript and proof-assistant artifact, not a journal publication, human peer review, or certification of priority.
