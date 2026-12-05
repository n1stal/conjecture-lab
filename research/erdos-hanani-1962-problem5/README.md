# Analytic-complete attainable sets for signed Cesàro-summable series

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md) · [Verification](VERIFICATION.md).

Both questions in Erdős–Hanani Problem 5 have negative answers: every signed C₁-attainable set is analytic, but one is analytic-complete under continuous reductions of analytic subsets of Baire space and hence non-Borel. Another has attainable set exactly ℝ∖(2ℤ+1), open and dense and nonmeager near every point of (0,2) without containing (0,2). No rearrangement is allowed; this is sign choice in the given order. The individual ranks of Borel attainable sets are not classified.

An isolated fresh replay checked 19 project modules (19 targets). The seventeen new modules replayed without warnings or errors; three ordinary inherited tactic-linter messages occur in EH1962Cesaro. All nineteen targets passed. Every successful warm/fresh native object hash matched, and all 7 declared terminal results report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, semantic/source and two final raw-audit reviews passed; this is not external peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped. The serial guard checks a Linux host with available memory (5.5 GiB threshold) and disk reserve.
