# Odd rings of Petersen negators refute the odd-order half of Chen–Shan’s Conjecture 1.2

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13793](https://aixiv.online/abs/2612.13793)

**Result.** For each odd k ≥ 5 the ring of k Petersen negators gives a nontrivial edge-chromatic 3-critical graph on 7k vertices with exactly k vertices of degree two. It cannot arise by vertex blowup, Hajós join or Meredith-type extension from smaller 3-critical graphs. The first example has 35 vertices and five degree-two vertices. The conjecture requires three.

**Original question and prior work.** [Chen and Shan, version 2, Conjecture 1.2](https://arxiv.org/pdf/2606.27131v2#page=3) pose the odd- and even-order questions separately. Their [data release](https://doi.org/10.5281/zenodo.23678968) gives the finite census. The ring construction and the negator obstruction are classical. See [Berman, Oliveros and Williams, §3.1](https://arxiv.org/abs/1707.05294v2) and [Allie on critical subgraphs of snarks](https://arxiv.org/abs/2201.07528v1). The contribution here is the proof of edge-criticality, the exclusion of all three operations and the application to the odd-order question. The even-order case and Conjecture 1.3 remain open in this paper.

**Review.** An independent AI reviewer checked the complete final TeX source, the deletion colorings, the cut argument and the hypotheses of each excluded construction. A separate reviewer examined the diagnostic code and data in isolation. The corrected package includes a fresh PDF built from this source. The reviewed TeX source has SHA-256 `098c6a802692c7352a04a1a820524509778859a8b05f43feadc0af7c2d28a3d2`.

**Scope of the checks.** The independent program reconstructed the 35-vertex graph, checked 50 deletion colorings and 4,560 pairwise edge conflicts, and found no 3-edge-coloring by exhaustive search. Both programs checked all 20,876 sets of at most three deleted edges. The witness generator writes a new JSON file, so run it in a copy. The independent program uses the graph and colorings, without validating every descriptive field in the JSON.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The targeted title, abstract and version searches found no earlier application to this conjecture. Broader metadata searches had gaps, and the graph family may have other antecedents. No claim of historical firstness is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The programs use only the standard library and require assertions to be enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
mkdir -p build/ring
cp checks/verify.py build/ring/
python3 -I -B build/ring/verify.py > build/verification.txt
cmp checks/witness-k5.json build/ring/witness-k5.json
cmp checks/verification.txt build/verification.txt
(cd checks && python3 -I -B independent-check.py) > build/independent-check.txt
cmp checks/independent-check.txt build/independent-check.txt
```
