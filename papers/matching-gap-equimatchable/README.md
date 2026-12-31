# Matching gap in XP and polynomial-time recognition of equimatchable sets

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13837](https://aixiv.online/abs/2612.13837)

**Result.** Let ν(G) be the largest size of a matching in G. For any vertex set S and integer k, an algorithm running in time n^(16k+O(1)) decides whether G has a maximal matching of size exactly ν(G) − k covering S, and finds one if it exists. So deciding whether the largest and smallest maximal matchings differ by at least k is in XP for the parameter k alone. Equimatchable sets can be recognized in polynomial time, and deciding whether a graph has one of size at most t is NP-complete.

**Original question and prior work.** [Deniz, Ekim, Hartinger, Milanič and Shalom](https://arxiv.org/abs/1612.08531v1) introduced these problems and asked all of these questions in Section 4. They proved W[1]-hardness for the gap, gave XP algorithms with an additional parameter, and proved the hardness we use for the last statement. [Ekim, Gözüpek, Hujdurović and Milanič](https://arxiv.org/abs/1708.04632v4) mention the case of gap one again. [He, 22 December 2026](https://worldresearchstate.com/research/papers/WRS-P012101/v/1/) studies a different gap, between equimatchability and well-edge-domination.

**Review.** An independent AI reviewer checked the complete final argument, including the counting identity, the reconstruction of the matching, the running time and the boundary cases. A separate reviewer audited both diagnostic programs in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `d74efe4bcf4316a3eacaa587f70b5bf1aa1a4591ccebb882e86c80fa83c1f6c3`. After the audit, the search note was updated, a link was added to one reference, and one sentence now names the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `3bf5463d1ae74247f0f6d1d4214604db80f23452dba9afa8f4bc23e66a4916df`.

**Scope of the checks.** Two programs compare the bounded search with full enumeration of maximal matchings on 3,099 small cases and 12,372 thresholds. They use brute-force matching routines, so they test correctness and not the running time.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The algorithm is not fixed-parameter tractable, and the known W[1]-hardness is unaffected. The graph modification questions from the 2017 paper remain open. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. Both programs use only the Python standard library. Run them with assertions enabled. Each takes about a second.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/check_unconstrained.py > build/unconstrained.txt
cmp checks/check_unconstrained.txt build/unconstrained.txt
python3 -I -B checks/check_required.py > build/required.txt
cmp checks/check_required.txt build/required.txt
```
