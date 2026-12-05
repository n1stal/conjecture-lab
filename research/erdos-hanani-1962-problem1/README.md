# The sharp forward-mass coefficient in Erdős–Hanani's 1962 Problem 1

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md) · [Verification](VERIFICATION.md).

The least coefficient in the forward-mass condition is exactly 2: if for every η>0 and every sufficiently large n the next floor(η n/a_n) terms have sum greater than C a_n+η, then C≥2 suffices for all real numbers to be signed C₁-attainable. Every C<2 admits a strictly positive divergent sequence satisfying the condition with no finite C₁-attainable point. Includes the original coefficient 1, small constant improvements, and a variable-small improvement. Sufficiency at 2 is the original authors' Theorem 2; the counterexamples establish matching necessity.

An isolated fresh replay checked 19 project modules (19 targets). The seventeen new modules replayed without warnings or errors; three ordinary inherited tactic-linter messages occur in EH1962Cesaro. All nineteen targets passed. Every successful warm/fresh native object hash matched, and all 6 declared terminal results report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, semantic/source and two final raw-audit reviews passed; this is not external peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped. The serial guard checks a Linux host with available memory (5.5 GiB threshold) and disk reserve.
