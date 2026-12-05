# Oscillating reciprocal polynomial approximation rates at order one

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md) · [Verification](VERIFICATION.md).

Constructs an entire function of order one with a₀=1 and every Taylor coefficient strictly positive, whose actual uniform reciprocal polynomial approximation error on [0,∞) obeys λ_n≤2^{−floor(n/64)} in every positive degree. Consequently limsup λ_n^(1/n)≤2^(−1/128)<1, but liminf λ_n^(1/n)=0, disproving the original implication. The paper also establishes lower order one, lower type zero, upper type 1/e and limsup≥e^(−40) for the same function; these optional refinements are mathematical-only, not claimed machine-checked.

An isolated fresh replay checked 9 project modules (9 targets). All targets replayed without warnings or errors. Every successful warm/fresh native object hash matched, and all 5 declared terminal results report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, semantic/source and two final raw-audit reviews passed; this is not external peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped. The serial guard checks a Linux host with available memory (5.5 GiB threshold) and disk reserve.
