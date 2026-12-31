# A Perfect Graph with Comparability Cover Number Two and Partition Number Three

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13821](https://aixiv.online/abs/2612.13821)

**Result.** A comparability graph is a graph whose edges can be oriented transitively. For a graph G, let c(G) be the least number of comparability subgraphs that cover its edges, and let p(G) be the least number that partition them. We construct a perfect graph with 15,379 vertices and 122,863 edges for which c(G) = 2 and p(G) = 3. The construction starts from a grid of triangles whose rows and columns are cliques. Added simplicial vertices then force the same edge into two different parts of any two-part partition.

**Original question and prior work.** [Gyárfás, Marits and Tóth, version 3, Problem 1](https://arxiv.org/pdf/2408.13523v3#page=13) ask whether p(G) = c(G) for every perfect graph. Tóth repeated the question in the [2026 Emléktábla booklet, p. 18](https://users.renyi.hu/~emlektab/Emlektab_book_2026.pdf#page=20). Our counting argument adapts their Proposition 16, a perfect graph with c = p = 3. [Rangineeni](https://doi.org/10.5281/zenodo.25733525) gave an unbounded gap for general graphs on 28 December 2026. That graph contains an induced five-cycle, so it is not perfect. For directed graphs with fixed orientations, [Fishburn and Spencer](https://doi.org/10.2140/pjm.1971.39.149) found a 2-versus-3 example in 1971, and [Gutowski, Jilg, Lauerbach and Rams](https://arxiv.org/abs/2610.37379v2) give a small one.

**Review.** An independent AI reviewer checked the complete final argument, including perfection, both covering orientations, the count of good cells, the six-vertex forcing gadget and the three-part partition. A separate reviewer audited the generator in isolation. Claude Code then read the full proof again before release and wrote a second checker that works from the graph file and the definitions. The audited TeX source has SHA-256 `ef0e6163db1870c826dbb97221989072909e519740fadbc266200e3549b5cfc2`. After the audit, the release gained one paragraph and two references on the directed examples, and one sentence now names the tool that prepared it. The header comment of the generator now points to the paper. The mathematics and the program logic are unchanged. The released TeX source has SHA-256 `bed33799f011284a340294917a277abf6dacde8bda2c283d92697fa03b87f840`.

**Scope of the checks.** The generator writes the graph with its two covering orientations and its three-part partition, and tests all 7,436 copies of the gadget. The second checker reads only that file. It confirms transitivity in all five classes, the structure that makes the graph perfect, and the gadget by trying every orientation. The lower bound p(G) ≥ 3 rests on the written proof. No solver run is claimed.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. We do not claim that the graph is smallest, or that the gap can be made arbitrarily large for perfect graphs. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. Both programs use only the Python standard library. Run them with assertions enabled. The generator writes the 4.3 MB graph file, whose checksum is tested below.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
cd build
python3 -I -B ../checks/controls.py > observed.txt
cmp ../checks/controls.txt observed.txt
echo "0625f917c3c86c395f8c95a5a9d936bf8b750f42cf6ec2e2ce8801141ff227c9  graph.json" | shasum -a 256 -c
python3 -I -B ../checks/check_graph.py graph.json > independent.txt
cmp ../checks/check_graph.txt independent.txt
```
