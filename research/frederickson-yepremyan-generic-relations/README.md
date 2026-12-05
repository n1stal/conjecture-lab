# Generic equal sums in finite vector spaces

Jaime Nistal and Codex (OpenAI), 5 December 2026. [Verified-only manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Literal formal statements](STATEMENTS.md).

The proof answers Frederickson–Yepremyan Questions 8.1 (all finite fields, prescribed equal-sums word, generic existence and half-energy threshold) and 8.2 (negative at the actual four-element field with simple binary affine configurations). A separate fully checked [companion](companion/papers/paper.pdf) addresses prescribed affine coefficient words with an opposite pair and sharp fourth-field nonconstant-word bounds. See [combined scope](RELEASE-STATEMENTS.md).

Run `python3 verify.py --audit-only` here for file and receipt integrity. For a strict fresh replay use the pinned elan toolchain and public Lake dependencies (`lake update`, `lake exe cache get`), then run `python3 verify.py`; alternatively supply `--packages /path/to/.lake/packages --lean /path/to/lean`. Repeat in `companion/` for the independent companion closure. No bundled project proof objects are needed. Recorded successful build receipts and standard-axiom lists are included; the separate companion maintains its original archive manifest.

This revised distribution presents only the verified theorem conclusions. See RELEASE-PROVENANCE.md for the scope-preserving manuscript revision and fresh source provenance. No claim of human peer review or editorial acceptance.
