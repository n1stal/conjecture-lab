# Fixed-parameter tractability of three-machine flow-shop makespan

Jaime Nistal · 31 December 2026 · Algorithms

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13803](https://aixiv.online/abs/2612.13803)

**Result.** All jobs visit three machines in the same order. For positive integer processing times bounded by p, we can compute the shortest possible makespan in time f(p) times a polynomial in the input length. The value algorithm handles binary job counts. For an explicit list of jobs it also recovers a schedule. The proof records two clock differences and counts every job type and idle step in a guarded walk.

**Original question and prior work.** [Mnich and van Bevern, §5.1, Open Problem 11](https://arxiv.org/pdf/1709.01670v3#page=6) ask this question for the ordinary flow shop. The [2018 paper](https://doi.org/10.1016/j.cor.2018.07.020) distinguishes open shops and no-wait schedules. [Johnson](https://doi.org/10.1002/nav.3800010110) supplies permutation dominance. [Gouleau’s formalization](https://doi.org/10.5281/zenodo.25663911) requires a dominated middle machine for the three-machine rule. The new argument keeps the multiplicities of every move, information missing from ordinary two-counter [endpoint reachability](https://doi.org/10.1145/3464794).

**Review.** An independent AI reviewer checked the complete final source against the original question, including permutation dominance, both directions of the clock encoding, the boundary cases of the walk decomposition and the bit complexity of schedule reconstruction. A separate reviewer audited the diagnostic code in isolation. The reviewed TeX source has SHA-256 `3d5a5fc7a33d8d01b32098de4e322e7cac5753b50dd4d8ee09f1acc1f32216a0`.

**Scope of the checks.** The diagnostic reproduced 1,487 permutation comparisons, 189 independent comparisons allowing different machine orders, 3,500 guarded-walk tests and 61,232 checks of exterior transitions. It tests the encoding and decomposition on finite inputs. It does not implement the general algorithm or measure its speed.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The result allows waiting between operations. It excludes blocking and no-wait variants. Zero durations are covered only when the operation keeps its place in the machine order. No practical speed or historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/check.py > build/observed.txt
cmp checks/check.txt build/observed.txt
```
