# A quadratic edge gap between nested bipartite graphs with equal extremal numbers

**Jaime Nistal. AI-assisted mathematical research and Lean formalization with OpenAI Codex.**

For every k≥12 there exist actual nested bipartite graphs G₁⊆G₂ on the same k vertices, both without isolated vertices, with equal ordinary Turán extremal numbers for every sufficiently large host order n and at least k²/288 more edges in G₂. The universal upper bound k²/4 gives sharp quadratic order, refuting the suggested O(k) bound in Erdős–Simonovits Problem 19. No exact leading constant or connected-pattern claim.

- [Paper (PDF)](../../papers/erdos-simonovits-1976-nested-quadratic-gap/paper.pdf) · [LaTeX source](../../papers/erdos-simonovits-1976-nested-quadratic-gap/paper.tex)
- [Exact statement crosswalk](STATEMENTS.md) · [Prior attribution](CREDITS.md) · [Reproducibility and provenance](PROVENANCE.md)

The exact fresh replay checked 7 project modules plus 9 exact pinned official Mathlib modules, with zero errors or warnings, and 3 terminal declarations using only propext, Classical.choice, Quot.sound. This is a kernel verification report, not independent human peer review.

## Reproducing

Run `python3 verify.py --audit-only` for source/receipt integrity. To rebuild, install the Lean toolchain in `lean-toolchain`, obtain pinned dependencies (`lake update` and `lake exe cache get`), then run `python3 verify.py` (or pass `--packages /path/to/.lake/packages --lean /path/to/lean`). The serial replay checks exact source hashes, official dependency revisions, and standard axiom closure; no proof OLeans ship with the package. The guard requires sufficient free memory and disk.
