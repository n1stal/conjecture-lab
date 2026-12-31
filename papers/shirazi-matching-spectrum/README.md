# The least eigenvalue of Shirazi's weighted perfect-matching matrix

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13846](https://aixiv.online/abs/2612.13846)

**Result.** The rows and columns of the matrix are the perfect matchings of 2k points, and its entries depend only on the cycle type of the union of two matchings. For every integer k ≥ 11, Shirazi’s weighting of three cycle types has row sum (2k−1)(2k−3)(2k−5)/15 − 1 and least eigenvalue −1. That eigenvalue occurs on exactly three irreducible summands, those indexed by (2k−2, 2), (2k−4, 4) and (2k−6, 6). This is the precise statement of Conjecture 4.1.

**Original question and prior work.** [Shirazi, October 2021, Conjecture 4.1](https://arxiv.org/abs/2110.02175v1) gave the matrix, the target summands and much of the calculation for the large ones. The [2022 thesis](https://doi.org/10.82465/5296) and the [2023 journal article](https://doi.org/10.1016/j.disc.2023.113444) retain the conjecture. The bound on set-wise intersecting families that motivated it is earlier work: mbilenko03 proved a stronger version in a [public Lean development](https://github.com/lefttosolve2/open-math-agents/pull/349444) merged on 24 December 2026, with a different weighted matrix. [Gupta and coauthors](https://arxiv.org/abs/2510.17135v2), [Lee](https://doi.org/10.5281/zenodo.24773722), [Bamberg and Klawuhn](https://arxiv.org/abs/2507.00813v2) and [Lindzey](https://arxiv.org/abs/2304.06629) study other matrices and designs in the same scheme.

**Review.** An independent AI reviewer checked the complete final argument, rederived the Jack polynomial coefficients and repeated the finite cases. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. It also computed eigenvalues directly from the matching matrices for k = 4 and 5, and the full spectrum for k = 11 to 16, with separate code. The audited TeX source has SHA-256 `1b611cc89d5f8b515d102057c0c0a8c46eb395613e0c76ec2a88ebfe8e76448b`. After the audit, one sentence was updated to name the tool that prepared this release, one sentence about the archived run was made clearer, and two pronouns were removed. The mathematics is unchanged. The released TeX source has SHA-256 `63a6d6d09fdb826d75c92f465f9f36fd41a575b489012fd46ed1cf114f97bf32`.

**Scope of the checks.** The finite computation is part of the proof. It settles k = 11 to 25 in exact rational arithmetic over 9,157 partitions, and two base cases of the dimension bound. The written argument covers every k ≥ 26. The second script also explores other weightings for k = 6 to 10, which are not part of the result.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The result concerns this particular matrix. It claims no novelty for the size of intersecting families and does not classify the largest ones. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. Both programs use only the Python standard library, and `check.py` imports `checks.py` from the same folder. Run them with assertions enabled. Each takes about a second.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
(cd checks && python3 -B check.py) > build/check.txt
cmp checks/check.txt build/check.txt
(cd checks && python3 -B checks.py) > build/checks.txt
cmp checks/checks.txt build/checks.txt
```
