# The capacity-one conjecture for components of polynomial lemniscates

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md).

For every nonempty compact K of logarithmic capacity one, C_n(K)/n tends to 1, where C_n is the maximal number of connected components of the open unit lemniscate of an actual monic degree-n polynomial whose roots lie in K. This resolves the residual arbitrary-compact capacity-one asymptotic conjecture of Ghosh and Ramachandran (arXiv:2312.13673, §2.1.1), not any exact-n conjecture. The general all-compact variational/profile formula in the separate mathematical supplement is not claimed as Lean-verified.

An isolated clean replay checked 16 project modules and 29 pinned official modules. All literal endpoints use only Lean’s three standard axioms. Independent mathematical, semantic/source, and raw/archive audits passed internally. No external human peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped.
