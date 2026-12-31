# A Weighted Drisko Theorem for Bipartite Matchings

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13781](https://aixiv.online/abs/2612.13781)

**Result.** In a bipartite graph with real edge weights, suppose each of 2n−1 indexed matchings has n edges and total weight at most K. There is a matching of n edges with distinct input labels and total weight at most K. The input matchings may have different supports. The proof contracts a partial matching, finds a negative cycle with distinct labels and lifts it to a matching of the required size.

**Original question and prior work.** [Aharoni and Briggs, Choice Functions, §10, Conjecture 10.2](https://arxiv.org/pdf/2107.12881v1#page=17) ask for this simultaneous size and weight guarantee. They suggest the geometric direction. The unweighted antecedents are [Drisko’s row-Latin result](https://doi.org/10.1006/jcta.1998.2894) and [Aharoni and Berger’s bipartite theorem](https://doi.org/10.37236/208). The proof uses [Bárány’s conic selection theorem](https://doi.org/10.1016/0012-365X(82)90115-7). The contribution is the signed-cost exchange argument for integral matchings. The proof gives existence and makes no running-time claim.

**Reading notes.** In the cycle lift, distinct actual arcs use distinct left endpoints. The nonroot tails are distinct matched pairs, and the single possible arc from the root starts at an unmatched left endpoint. Thus the arcs also record distinct graph edges. In a simple graph an actual loop at a nonroot vertex j records the matched edge itself and has zero shifted cost. The proof still allows different input labels on that edge.

**Review.** An independent AI reviewer checked the final manuscript, including the cost shift, virtual arcs, cycle lifting and limiting argument. A separate reviewer examined the two diagnostic scripts in isolation. The reviewed TeX source has SHA-256 `079ab5263d1ad1dba5f0a18970dc2096fa0acdbd308d334f3e48c11257b8ed43`.

**Scope of the checks.** The first program enumerated 15,523 partial matchings and 6,167 cycles. The second checked 30,080 colored matchings and 7,862 cycles using a different enumeration. The tests include signed weights and overlapping supports. The examples are finite and seeded. One trailing space was removed from the first script after review. Its Python syntax tree and output were checked against the reviewed program.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The searches found no earlier proof of the simultaneous integral size and cost guarantee. Coverage of older deposits varies, and this result carries no claim of historical priority.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The programs use only the standard library and require assertions to be enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/exact_controls.py > build/exact_controls.txt
cmp checks/exact_controls.txt build/exact_controls.txt
python3 -I -B checks/independent-controls.py > build/independent-controls.txt
cmp checks/independent-controls.txt build/independent-controls.txt
```
