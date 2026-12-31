# Quantum violation of all proper bipartite Bell facets opposite at most four binary measurements

Jaime Nistal · 31 December 2026 · Quantum information

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13817](https://aixiv.online/abs/2612.13817)

**Result.** Give one party at most four measurements with two possible outcomes each. The other party may have any finite number of measurements and finite outcome sets. Every facet of the full bipartite local probability polytope except a positivity facet then has a strict quantum violation with two qubits. Marginal terms are allowed. A rank bound restricts how the classical strategies that attain equality can fit together.

**Original question and prior work.** This advances [IQOQI Problem 26.B](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states) and [N17](https://openquantumproblems.com/p/N17). [Ramanathan, Theorem 3](https://arxiv.org/abs/2004.07673v1) treats almost-quantum correlations. Our [3 December notebook](https://github.com/n1stal/conjecture-lab/tree/f32a4dda355a50058b248ccbaf62f439712e0584/research/bell-asymmetric-cases-evidence) and [Eriksson, Theorems 1 and 5](https://airr.science/papers/ARR-2026-4T54AK3M5190SSAH/versions/v1/) cover smaller families. Eriksson obtains stronger conclusions about the choice of state there. [Takimoto](https://doi.org/10.5281/zenodo.23538697) gives exact certificates for two fixed lists. The advance here is four binary measurements with no fixed bound on the other party’s finite scenario.

**Review.** An independent AI reviewer checked the full final source, including the rotation argument, contact ranks, equality cases and reductions to smaller scenarios. A separate reviewer examined the arithmetic script in isolation. The reviewed TeX source has SHA-256 `7b19e78be26e7777c1fd3bd45802011471d828647d1532bfe943ea45db047c8c`.

**Scope of the checks.** The program checks integer bounds, triangle counts and all 4,368 five-vertex subsets of the four-dimensional cube. It counts adjacent pairs, at most five of the ten pairs, so at least five are nonadjacent. These are arithmetic checks. The paper proves the general statement without enumerating all facets.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The unrestricted problem remains outside this result. The theorem does not determine a maximum violation or prescribe a state in advance. The search did not cover every full text and establishes no historical priority.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Node.js 26.13.1. The command supplies the logging function used by the arithmetic check. It requires no additional packages.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
{ printf '%s\n' 'const text=(...xs)=>console.log(...xs);'; cat checks/verify_counts.js; } |
  node --permission --no-addons --disallow-code-generation-from-strings - > build/observed.txt
cmp checks/verify_counts.txt build/observed.txt
```
