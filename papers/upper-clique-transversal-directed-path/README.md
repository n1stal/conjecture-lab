# Upper Clique Transversal is NP-complete on directed path graphs: an alternative exposition

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13797](https://aixiv.online/abs/2612.13797)

**Priority correction · 31 December 2026.** [Blake Stone’s manuscript of 27 December 2026](https://github.com/blakestone-x/math/blob/4503e8eb7d65ce2254a06ef6c4cc189c31b2b709/Graph-Theory/Jaffke-deLima-Nikabadi-UCT-Directed-Path-Graphs-20261228/Proof.md) already proves this theorem, by the same reduction and with the same formula for the optimum. We missed this work in our first edition.

**Result.** Deciding whether a directed path graph has an inclusion-minimal transversal of its maximal cliques of size at least k is NP-complete. This holds even with a supplied representation by directed paths of at most two edges on a star with every arm subdivided once. Stone’s host tree subdivides each arm twice. Ours is smaller because we allow one-vertex paths, which Stone avoids. The reduction gives the exact optimum as the number of source vertices plus the largest number of edges in a spanning star forest.

**Original question and prior work.** [Jaffke, de Lima and Nikabadi, MFCS 2026, §5](https://doi.org/10.4230/LIPIcs.MFCS.2026.99) ask about directed path graphs after giving a polynomial algorithm for the rooted class. The construction adapts the pendant pairs from [Milanič and Uno, Theorem 3.11](https://arxiv.org/abs/2309.14103v4). The incidence representation uses earlier ideas of [de Figueiredo and coauthors](https://doi.org/10.1002/net.22220) and [He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P014001/v/1/). [Gollin and coauthors](https://arxiv.org/abs/2610.04917v2) address a different parameterized problem on general graphs. The rooted class retains its polynomial algorithm.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/72af60c84cb9e1dcc4349402374cef0af0239df2/papers/upper-clique-transversal-directed-path).

**Review.** An independent AI reviewer checked the complete final source, including the path representation, list of maximal cliques, exact optimum and assumptions of the source problem. A separate reviewer examined the diagnostic script in isolation. The reviewed TeX source has SHA-256 `dc9261cb3c57e5e0d9dae17c8a286d292a6437027a8214a0d0e1e525325a7411`. For the priority correction, Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The TeX source of this edition has SHA-256 `042896350dc23c4405fa94cf2fbd506f6f690975d7d4f76ca948d5e392e70693`.

**Scope of the checks.** The finite test examined 840 source graphs, 10,684 maximal cliques and 420,808 minimal transversals. It compares the claimed optimum with direct enumeration and the domination formulation. The proof in the paper establishes the reduction for all eligible inputs.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The first priority search covered the cited sources, recent preprints, DataCite, World Research State and aiXiv and missed Stone’s work. The aiXiv record contains the first edition. We make no priority claim for the theorem.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The programs use only the standard library and require assertions to be enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/controls.py > build/controls-output.txt
cmp checks/controls-output.txt build/controls-output.txt
```
