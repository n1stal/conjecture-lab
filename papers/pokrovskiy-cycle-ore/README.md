# A seven-vertex counterexample to Pokrovskiy's cycle–Ore conjecture

Jaime Nistal · 1 January 2027 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00042](https://aixiv.online/abs/2701.00042)

**Result.** A connected graph on seven vertices disproves Pokrovskiy’s Conjecture 6.10. After deleting any allowed cycle, including the empty set, a vertex or an edge, some two adjacent vertices have degrees summing to more than the number of remaining vertices minus two.

**Original question and prior work.** [Pokrovskiy’s published Conjecture 6.10, page 20](https://discovery.ucl.ac.uk/id/eprint/10156877/1/1-s2.0-S0012365X22003673-main.pdf#page=20), [arXiv v2, page 25](https://arxiv.org/abs/1607.03348v2) and the [author’s problem list](https://alexeypokrovskiy.com/OpenProblems.html) use the order of the remaining graph. The [first arXiv version](https://arxiv.org/abs/1607.03348v1) instead uses the original order. The example leaves that weaker inequality intact. [Bessy and Thomassé](https://doi.org/10.1016/j.jctb.2009.07.001) prove a partition into a cycle and a cycle in the complement. This example still has such a partition.

**Proof idea.** Start with a complete bipartite graph with parts of size two and three. Join two vertices of the larger part and attach a two-edge path at the third. The path edges are bridges. Two symmetries reduce all 23 possible deletion sets to 15 cases, each with an explicit edge witnessing failure.

**Scope.** This refutes the residual-order inequality in the published statement. The weaker inequality in arXiv v1 and the Bessy–Thomassé partition theorem are consistent with the example.

**Verification.** An independent AI review checked every row of the table and enumerated the allowed supports separately. The release check compared the bound and cycle conventions across both arXiv versions and the journal article. The review covered the final TeX source with SHA-256 `aca062abf30584d6d433ae956a253ea1bb5079fbf4a5c8edf4776bc503e7696b`.

**Reproduction checks.** The proof uses only the table and the symmetries. The script checks the seven ordinary cycles and all 23 deletion sets, then exhausts the 33,867 labelled simple graphs on one through six vertices. The empty graph passes vacuously. A separate release check with the NetworkX 3.7 graph atlas tested Ore’s condition directly in the complement and also found no smaller example. Minimality is a computational conclusion.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) and AI agents developed the argument and manuscript under Jaime Nistal’s direction. OpenAI Codex checked the release files and reproduced the diagnostics. There has been no human peer review or Lean formalization.

**Priority check.** On 1 January 2027 we compared the cited statements with recent preprints, DataCite titles and descriptions, World Research State, aiXiv and public proof repositories. Indexing and keyword coverage are incomplete. We make no claim of absolute priority.

## Reproduction

Run these commands from the paper directory with assertions enabled. The checks use only the Python standard library. The release was tested with Python 3.13.16 and Tectonic 0.17.0. The supplied PDF was built with pdfLaTeX. A new build can differ in pagination or metadata. The commands leave the new files in a fresh temporary directory.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
base="$PWD"
out="$(mktemp -d)"
cd "$out"
python3 -I -B "$base/checks/check.py" > expected.txt
cmp "$base/checks/expected.txt" expected.txt
tectonic --untrusted --outdir "$out" "$base/paper.tex"
```
