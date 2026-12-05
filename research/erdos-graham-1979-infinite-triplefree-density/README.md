# Sharp natural and logarithmic densities of infinite triple-free sets

**Jaime Nistal. AI-assisted mathematical research and Lean formalization with OpenAI Codex.**

The greatest existing natural density, greatest lower natural density, and greatest upper logarithmic density of infinite sets avoiding every positive-integer triple {x,2x,3x} are exactly 3/4, attained by even 3-adic valuation. An explicit infinite avoiding set has upper natural density at least 7/9, answering the second historical question affirmatively. The finite extremal constant and its irrationality (numbered Erdős problem 168) remain open; the rigidity theorem is independently audited mathematics only.

- [Paper (PDF)](../../papers/erdos-graham-1979-infinite-triplefree-density/paper.pdf) · [LaTeX source](../../papers/erdos-graham-1979-infinite-triplefree-density/paper.tex)
- [Exact statement crosswalk](STATEMENTS.md) · [Prior attribution](CREDITS.md) · [Reproducibility and provenance](PROVENANCE.md)

The exact fresh replay checked 7 project modules, with zero errors or warnings, and 6 terminal declarations using only propext, Classical.choice, Quot.sound. This is a kernel verification report, not independent human peer review.

## Reproducing

Run `python3 verify.py --audit-only` for source/receipt integrity. To rebuild, install the Lean toolchain in `lean-toolchain`, obtain the pinned dependencies (`lake update` and `lake exe cache get`), then run `python3 verify.py` (or pass `--packages /path/to/.lake/packages --lean /path/to/lean`). The serial replay checks exact source hashes, official dependency revisions, and standard axiom closure; no proof OLeans ship with the package. The guard requires sufficient free memory and disk.
