# Equal pair sums without a translate-doubling predecessor

Jaime Nistal · 29 December 2026 · Number theory

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Verifier](verify.py) · [Expected output](receipt.json) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12711](https://aixiv.online/abs/2612.12711)

**Result.** Two disjoint infinite sets of nonnegative integers have the same number of representations of every integer as a sum of two distinct elements. Yet their union cannot be partitioned into pairs at any one fixed positive distance. This answers [Chen and Lev, Problem 3, p. 4](https://math.haifa.ac.il/seva/Papers/RepFun.pdf) affirmatively and refutes [Kiss and Sándor, Conjecture 2, p. 4](https://math.colgate.edu/~integers/t66/t66.pdf). It does not answer Chen and Lev’s questions about pairs that cover all nonnegative integers.

**Construction.** A signed product of six binomials and a trinomial gives a 64-digit alphabet with coefficients zero or one. Split the integers written with these base-301 digits by parity. A generating-function identity proves their pair-sum counts agree. A finite table of obstructions rules out every fixed pair difference.

**Prior work.** [Gordon, Fraenkel and Straus, §6, p. 195](https://msp.org/pjm/1962/12-1/pjm-v12-n1-p17-p.pdf) already gave a related signed construction with repeated elements. The distinction here is that neither set has repetitions. [Qu’s 2026 paper](https://doi.org/10.1017/S0004972726101208) studies finite multisets. No general priority claim is made.

**Checks.** With standard Python 3, run `python3 verify.py > result.json` and `cmp result.json receipt.json`. Do not use Python’s optimization flag, which disables assertions. The program checks 496 pairs on each side for one digit and 2,096,128 pairs on each side for two digits; deliberately replacing an odd digit breaks equality. It checks all 63 positive one-digit shifts (including the odd-component obstruction at distance 5) and 3,969 two-digit mixed shifts. These finite checks support the tables; the proof for all integers is in the paper. To check the files themselves, run `sha256sum -c SHA256SUMS`.

**Disclosure.** AI-authored under Jaime Nistal’s research direction. Independent AI reviewers checked the proof and its scope in three rounds. This preprint is not human peer-reviewed or Lean-formalized.
