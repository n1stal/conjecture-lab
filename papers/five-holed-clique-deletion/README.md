# Making 5-holed graphs chordal by deleting cliques

Jaime Nistal · 1 January 2027 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00085](https://aixiv.online/abs/2701.00085)

**Result.** For every positive integer k, we construct a connected graph on 8k − 3 vertices in which every induced cycle of length at least four has length five. It has no clique cutset and has tree-independence number two. Making it chordal requires exactly k clique deletions. The case k = 3 gives a 21-vertex counterexample to Problem 8 of the 2024 Barbados Graph Theory Workshop.

**Original question.** Linda Cook, Clément Dallard and Nicolas Trotignon asked if every connected 5-holed graph is coconut-separable. This means that it has a clique cutset or deleting two cliques makes it chordal. See page 2 in the [Oxford problem list](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2) and the [Princeton copy](https://web.math.princeton.edu/~tunghn/2024bbd.pdf#page=2).

**Proof.** Each step preserves two cliques with a restriction on the induced paths between them. The step adds an induced pentagon with no edges to the earlier pentagons. Each clique meets at most one pentagon, so at least k cliques are needed. The construction also exhibits k cliques that suffice. The argument leaves the tree-independence question for the entire class unresolved. We make no claim that 21 vertices are necessary.

**Prior work.** [Cook et al.](https://doi.org/10.1016/j.jctb.2024.04.006) treat hole lengths at least seven. [Rong Wu](https://arxiv.org/abs/2612.22302v1) proves structure results with additional hypotheses in Theorem 1.1 and Corollary 1.2. The proof uses the path test in his Lemma 8.1. His Example 8.2 becomes chordal on deleting a single clique. Theorem 8.3 gives a recursive characterization of 5-holed graphs. Our extension preserves the conditions needed for an unbounded family of obstructions.

**Verification.** An independent AI reviewer checked the exact final proof and Python diagnostic and found no gap. For the 21-vertex graph the reviewer independently scanned all 2,097,152 vertex subsets and found 58 edges, 42 holes of length five, and 151 cliques including the empty clique. All 11,476 unordered pairs of cliques, allowing repetition, leave a hole. A separate construction using NetworkX 3.7 reproduced the counts for all seven rows in the paper. These finite checks supplement the proof by induction.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) and AI agents developed the initial finite construction under Jaime Nistal’s direction. OpenAI Codex found the repeated extension, proved the exact deletion and tree-independence bounds, and wrote the paper and diagnostic. A separate Codex agent reviewed the final source and checker. There has been no human peer review.

**Lean update, 1 January 2027.** The [general proof](../../Proofs/BarbadosFamily.lean) checks the full theorem for every positive k, including the exact deletion bound and tree-independence number two. The [standalone proof](../../Proofs/Barbados.lean) checks the 21-vertex counterexample and the negative answer to Barbados Problem 8 directly. The first edition predates both formalizations. See the [verification audit](../../results/five-holed-clique-deletion/audit.md) and [written argument](../../results/five-holed-clique-deletion/PROOF.md).

**Priority check.** On 1 January 2027 we compared the original statements, recent preprints, DataCite titles and descriptions, World Research State, Left to Solve, aiXiv and public proof repositories. Indexes have coverage limits. We make no claim of absolute priority.

## Reproduction

The reviewed TeX source has SHA-256 `655493192099be17b1072b1fc4919e8838a0ad4e7e867ea03201a1fe39aeebfc`. The [Python diagnostic](checks/check.py) constructs the graphs for k = 1 through 7, enumerates holes and cliques, checks connectivity after deleting each clique, verifies the stated tree decompositions and deletion sets, and runs three negative controls. Run with assertions enabled from this directory. The release used Python 3.13.16 with the standard library and Tectonic 0.17.0.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
out=$(mktemp -d)
python3 -I -B checks/check.py > "$out/observed.txt"
diff -u checks/expected.txt "$out/observed.txt"
SOURCE_DATE_EPOCH=1798761600 tectonic --untrusted --outdir "$out" paper.tex
```
