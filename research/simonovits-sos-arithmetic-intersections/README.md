# Two questions of Simonovits and T. Sós on arithmetic-progression intersections

**Jaime Nistal and Codex (OpenAI), December 2026.** [Read the paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Which open questions?](STATEMENTS.md) · [Verification](VERIFICATION.md) · [Credits and provenance](CREDITS.md).

The old 5/3 exponent for pairs with nontrivial progression intersections is not sharp: a uniform 3/2 bound holds. Further, every extremal mixed family consists of progressions for large n, simultaneously for all 2≤k<n. This is a research manuscript, not a journal publication or endorsement.

## Reproduce

1. In a clean extraction on Linux, run `python3 verify.py --audit-only`. This checks the distributed files and prior source receipts without needing Lean.
2. Install [elan](https://lean-lang.org/install/) if necessary, then from this directory run `lake update` and `lake exe cache get` to fetch the pinned Lean/mathlib dependencies. Do not supply any other project objects.
3. Run `python3 verify.py`. The script checks every dependency commit, selects the pinned Lean version, builds the complete local transitive source closure in a new object tree one module at a time, and checks every reported main-axiom list. With dependencies already available, `python3 verify.py --packages /absolute/path/to/.lake/packages --lean /absolute/path/to/lean` uses them offline. A fresh run will not reuse an objects/ directory. Allow at least 5.5 GiB free RAM.

[Citation metadata](CITATION.cff) and [BibTeX](CITATION.bib). To cite after public release, add the immutable release/commit identifier and cite Simonovits and T. Sós separately. No DOI or registration number is asserted here.
