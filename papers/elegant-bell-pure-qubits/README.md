# The sharp elegant Bell bound for a prescribed pure two-qubit state

Jaime Nistal · 31 December 2026 · Quantum information

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13866](https://aixiv.online/abs/2612.13866)

**Result.** For a pure two-qubit state of concurrence C, the greatest absolute score in Gisin’s elegant Bell experiment is 6 for C² ≤ 1/2 and 12C²/√(4C² − 1) above that threshold. The optimization allows arbitrary binary measurements on a single copy. A violation is possible exactly when C > 1/√2.

**Original question and prior work.** [Gisin, Appendix B](https://arxiv.org/abs/quant-ph/0702021) defines the expression. At C = 3/4 the squared optimum is 729/20, whereas the squared bound in [Hu et al., Eqs. (6) and (26)](https://arxiv.org/abs/2412.06345v2) is 34. The paper also gives a Bell-diagonal example relevant to [Bhowmick et al., Corollary 1](https://arxiv.org/abs/2408.10350v1). The universal maximum 4√3 is known. The fixed-state formula here does not cover all mixed states.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the square-root inequality, global optimization, extremal binary measurements and explicit attaining strategy. The exact checker verifies equality at each of 118 sampled optimizers. The independent program also runs 13,200 numerical checks, including deterministic measurements.

The reviewed source has SHA-256 `2249cd118fb99e71a1d0a658b7fe4db0588aa4886c45b95f1519f4f6d770ae55`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release, revised the diagnostics and reran them. This preprint has no human peer review or Lean formalization.

## Reproduction

The PDF was built from the reviewed source with Tectonic 0.17.0. The Python checks use CPython 3.12, SymPy 1.14.0 and NumPy 2.3.5. Keep assertions enabled. The first script verifies algebra and rational comparisons exactly. The second includes numerical comparisons with tolerances. Each run should match the adjacent text file. Finite tests supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3.12 -m venv build/venv
build/venv/bin/python -m pip install sympy==1.14.0 numpy==2.3.5
for f in checks/*.py; do
  build/venv/bin/python -I "$f" > build/observed.txt
  diff -u "${f%.py}.txt" build/observed.txt
done
```
