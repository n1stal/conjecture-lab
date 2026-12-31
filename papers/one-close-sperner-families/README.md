# The Linear Bound for One-Close Sperner Families over a Fixed Alphabet

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13811](https://aixiv.online/abs/2612.13811)

**Result.** Compare two words coordinate by coordinate. Count separately how often each is larger. If the smaller count is exactly one for every pair, a family of length-n words over a fixed alphabet of size q ≥ 2 has size at most a constant depending on q times n. This matches the order of the known lower bound. The proof extracts a constant fraction of the family and orders it so that one comparison matrix is triangular. Its rank is at most (q−1)n + 1.

**Original question and prior work.** [Nagy and Patkós, version 3](https://arxiv.org/pdf/1908.01744v3#page=7) and the [journal article](https://doi.org/10.1007/s00373-021-02280-2) give an upper bound of order n<sup>q−1</sup> and ask for a linear bound. Nagy restated the problem in the [2023 Emléktábla booklet, p. 14](https://users.renyi.hu/~emlektab/Eml%C3%A9kt%C3%A1bla14%281%29.pdf#page=16). Their construction gives (q−1)(n−1) words. [Xu and Yip](https://arxiv.org/abs/2210.02409v4) and [Ge, Xu and Zhao](https://arxiv.org/abs/2607.22298v1) concern restricted differences of ordinary sets. Here the alphabet can have more than two symbols.

**Review.** An independent AI reviewer checked the complete final source, including the partition by weight, the recursion on changed coordinates, the ordering and the rank estimate. A separate reviewer audited the diagnostic code in isolation. The reviewed TeX source has SHA-256 `39a39613043b8b7c745837f71ab8ecfc42741da14322383dc1913ed237dfc44e`.

**Scope of the checks.** The deterministic run checked 4,051 families, 24,231 words, 160,395 pairs, 32,315 recursion nodes and 36,447 matrix entries. It checks the structure used in the proof. The rank estimate is analytic.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The bound does not determine the sharp coefficient or the exact extremal number. The workshop solution list did not cover all of 2026. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/controls.py > build/observed.txt
cmp checks/controls.txt build/observed.txt
```
