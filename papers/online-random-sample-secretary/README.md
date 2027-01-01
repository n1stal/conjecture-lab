# Exact optimality for multiple-choice secretary selection with an online random sample

Jaime Nistal · 1 January 2027 · Algorithms

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00045](https://aixiv.online/abs/2701.00045)

**Result.** A dynamic program gives the exact minimax ratio for choosing up to k items when a random prefix is followed by an adversarial order. The payoff is the largest chosen value divided by the largest input value. The optimal rule can accept the first item. For fixed k and a fixed positive sample fraction, optimally tuned thresholds from the original paper attain the same limiting ratio.

**Original question and prior work.** [Wasim, Davies, Tomer and Das](https://openreview.net/forum?id=QaYdB3AQtP) pose the optimality question after Theorem 2 and in Section 5 of [their conference paper](https://lacuna.tiptreesystems.com/pdf/art_54d9dd64d0dd4d3fb54e03298ca67dc1). Their sample arrives online, so the learner can select from it. [Kaplan, Naori and Raz, Theorem 2.3](https://arxiv.org/abs/1907.05350) use an increasing suffix with a sample observed offline and a single choice. [Chan, Chen and Jiang](https://doi.org/10.1137/1.9781611973730.78) develop thresholds for fully random order.

**Proof idea.** Condition on how many items exceed the sample maximum. An increasing sequence of these items gives the worst suffix for an algorithm that observes ranks. Backward induction gives time-dependent caps on selections. A finite Ramsey argument transfers the upper bound to randomized algorithms that observe numerical values.

**Scope.** For n greater than k and a nonempty sample, the optimized lower bound in the original paper is within 1/n + k(k+1)/(2(n−k)) of the finite optimum. We make no claim about a particular numerical optimizer, maximizing the sum of the choices, or interleaved arrivals.

**Verification.** An independent AI review checked the source model, suffix argument, dynamic program, monotonicity of the thresholds, randomized-history coupling, limiting system and boundary cases. The review covered the final TeX source with SHA-256 `5677f19392c9e5d89ab54d7dec94493534a4f292baee6f0121dfd772964b96e1`.

**Reproduction checks.** The calculations compare the value with all 276,327 permutation replays over 140 parameter settings through n = 7, an independent small decision tree and 7,801 threshold families. The separate replay checks the values of the labels actually selected under three binary thresholds per successful run. The release scripts close output files before reporting success and refuse to overwrite a result.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) and AI agents developed the argument and manuscript under Jaime Nistal’s direction. OpenAI Codex checked the release files and reproduced the diagnostics. There has been no human peer review or Lean formalization.

**Priority check.** On 1 January 2027 we compared the cited statements with recent preprints, DataCite titles and descriptions, World Research State, aiXiv and public proof repositories. Indexing and keyword coverage are incomplete. We make no claim of absolute priority.

## Reproduction

Run these commands from the paper directory with assertions enabled. The checks use only the Python standard library. The release was tested with Python 3.13.16 and Tectonic 0.17.0. The supplied PDF was built with pdfLaTeX. A new build can differ in pagination or metadata. The commands leave the new files in a fresh temporary directory.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
base="$PWD"
out="$(mktemp -d)"
cd "$out"
python3 -I -B "$base/checks/check.py" > check.txt
cmp "$base/checks/check.txt" check.txt
cmp "$base/checks/check.json" check.json
python3 -I -B "$base/checks/check_thresholds.py" > thresholds.txt
cmp "$base/checks/thresholds.txt" thresholds.txt
cmp "$base/checks/thresholds.json" thresholds.json
python3 -I -B "$base/checks/cold.py" > cold.txt
cmp "$base/checks/cold.txt" cold.txt
cmp "$base/checks/cold.json" cold.json
tectonic --untrusted --outdir "$out" "$base/paper.tex"
```
