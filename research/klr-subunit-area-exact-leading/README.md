# Exact leading asymptotics of subunit polynomial lemniscate area

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Exact formal statement crosswalk](STATEMENTS.md).

For every fixed real 0<t<1, the infimum actual planar Lebesgue area of strict modulus-t sublevels of monic complex degree-n polynomials with roots in the closed unit disk, multiplied by n, converges to −π log(1−t²). The same exact limit holds with unit-circle roots. This proves the original 2025 fixed-subunit order conjecture, with the exact multiplier. The genuine inverse-fiber area formula and exact integrated kernel are also Lean-verified; no unit-level or varying-level result is claimed in this edition.

All 31 supplied project modules passed isolated fresh verification against pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; 4 exact terminal declarations have only propext, Classical.choice and Quot.sound. Source, raw receipts, original closure manifest and current integrity manifest are included. No source or verification receipt has changed for this narrowed manuscript edition.

Run python3 verify.py --audit-only to check distribution integrity. For a strict replay start from a clean source directory, install the pinned Lean/Lake dependencies and run python3 verify.py, or provide --packages and --lean for an existing pinned setup. No compiled project cache is shipped. Independent internal audits do not constitute human peer review or certified priority.
