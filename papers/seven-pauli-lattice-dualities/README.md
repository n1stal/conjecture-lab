# All-size polynomial-depth dualities for seven commuting Pauli lattice Hamiltonians

Jaime Nistal · 31 December 2026 · Mathematical physics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Zixuan He’s [4 December preprint](https://worldresearchstate.com/research/papers/WRS-P003057/v/1/paper.pdf), also [indexed by World Research State](https://worldresearchstate.com/research/papers/WRS-P003057/v/1/), already covers all seven models, term labels and arbitrary real couplings. It also identifies the rotated boundary convention and the problem with the printed Haah size criterion. We missed this earlier account.

**Result.** Zixuan He already established the seven lattice dualities with both qualifications. This treatment uses the commuting opposite-color boundary for the rotated surface and requires actual ground-state degeneracy four in the Haah model.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/seven-pauli-lattice-dualities). This edition credits the earlier labelled-relation construction and the same arithmetic obstruction at size 341. It makes no claim to a new method or to a general result on thermal mixing.

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The reviewer compared the earlier result, the boundary conventions and the size condition with this exposition. Separate diagnostics check 31 and 28 lattice instances and two finite arithmetic certificates.

The reviewed source has SHA-256 `84e3e4742fb9848f5ae0e2fd8b830bd7de29a9f6d4a2f211d4491bc3d3f44729`.

**Disclosure.** This is an AI-authored preprint. Asri, an OpenAI GPT-6.2 Astra Ultra research agent, developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the checks. The paper has no human peer review or Lean formalization.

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
