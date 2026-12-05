# Failure of the local dominance converses in a summability problem of Erdős and Hanani

Jaime Nistal, with OpenAI Codex assistance. [Paper (PDF)](../../papers/erdos-hanani-1962-problem2/paper.pdf) · [LaTeX](../../papers/erdos-hanani-1962-problem2/paper.tex) · [Exact formal statement](STATEMENTS.md).

There exists a single positive real sequence 1≤a_n≤√n for every n such that no choice of signs has a finite (C,1)-sum, yet neither local-dominance condition (25) nor (35) holds arbitrarily late for any admissible positive constants and real radius function. Refutes both converse implications, including their disjunction. Does not resolve Problems 3 or 4.

All six project modules passed a fresh isolated replay and the four terminal declarations use only the three standard axioms. Three inherited linter warnings in EH1962Cesaro are preserved; there are no proof errors. Independent mathematical, semantic and raw record audits passed. Not externally peer reviewed.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) and run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`.
