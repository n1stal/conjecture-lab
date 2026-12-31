# All-size polynomial-depth dualities for seven commuting Pauli lattice Hamiltonians

Jaime Nistal · 31 December 2026 · Mathematical physics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Zixuan He’s [4 December preprint](https://worldresearchstate.com/research/papers/WRS-P003057/v/1/paper.pdf), also [indexed by World Research State](https://worldresearchstate.com/research/papers/WRS-P003057/v/1/), already covers all seven models, term labels and arbitrary real couplings. It also identifies the rotated boundary convention and the problem with the printed Haah size criterion. We missed this earlier account. [Original edition](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/seven-pauli-lattice-dualities).

**Result.** Zixuan He already established the seven lattice dualities with both qualifications. This treatment uses the commuting opposite-color boundary for the rotated surface and requires actual ground-state degeneracy four in the Haah model.

**Original question and prior work.** [Páez-Velasco et al., Table I and Appendix C](https://arxiv.org/abs/2508.00126v2) verified these structures at finite sizes and proved the two-dimensional toric case analytically. The rotated boundary follows their figure. The printed arithmetic test for Haah’s model admits L = 341, where [Haah’s Corollary 9.1](https://arxiv.org/abs/1204.1063v4) gives degeneracy 2²⁴². [Weinstein, Ortiz and Nussinov, Eq. (18)](https://arxiv.org/abs/1907.04180v2) already gave the chain duality at degeneracy four. The present contribution is a common constructive argument under the stated restrictions.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The audit covered the relation spaces, signs, tree coordinates, boundary conditions and size qualification. Separate diagnostics check 31 and 28 lattice instances. The finite calculations for 341 and 455 check the arithmetic obstruction. They do not independently establish a general degeneracy formula.

The reviewed source has SHA-256 `7abf63594c8fe189f7bde0f392b6a820af8765fe137b106b1e3f8b58fef19f54`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release, revised the diagnostics and reran them. This preprint has no human peer review or Lean formalization.

## Reproduction

The PDF was built from the reviewed source with Tectonic 0.17.0. The checks use Node.js 26.13.1 with no external packages. The first line sent to Node defines the output function used by the original test environment. Each run should match the adjacent text file. Finite tests supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
for f in checks/*.js; do
  { printf '%s\n' 'const text = (...xs) => console.log(...xs);'; cat "$f"; } |
    node --permission --no-addons --disallow-code-generation-from-strings - > build/observed.txt
  diff -u "${f%.js}.txt" build/observed.txt
done
```
