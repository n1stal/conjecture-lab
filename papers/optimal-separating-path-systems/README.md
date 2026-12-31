# Optimal vertex-separating and identifying path systems are NP-complete

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** Deciding whether the information bound is attainable is NP-complete for both weak vertex separation by paths and identifying path covers, even on two split graphs joined by a single bridge. The bounds on n vertices are ⌈log₂ n⌉ and ⌈log₂(n + 1)⌉ respectively. The second problem requires every vertex to be covered. Paths are simple and need not be induced.

**Original question and prior work.** [Biniaz et al., §9, Conjecture 1](https://doi.org/10.46298/dmtcs.12743) ask about weak separation. [Foucaud and Kovše, §5](https://doi.org/10.1016/j.jda.2013.07.006) ask about identifying path covers. [Schubr’s length-constrained recognition result](https://research.luminaryoddities.org/LO-2026-0241/v/1) prescribes the number of vertices per path. Here it is the number of paths that is bounded. The proof leaves the tree cases open.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The audit checked the bridge reduction, signatures, completeness and recovery of a source witness. The two diagnostics cover 768 and 648 source graphs. Negative cases compare the source and an intermediate block only. The independent elimination-order tests cover 196 of 200 sampled constructions.

The reviewed source has SHA-256 `6bde8313e5089dbd8d4dd1e34dcda7d573fa69a02bba3f7d17da9304f76d8522`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
