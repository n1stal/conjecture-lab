# The List-Size Factor Is Necessary in Transductive Online Learning

Jaime Nistal · 1 January 2027 · Learning theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00066](https://aixiv.online/abs/2701.00066)

**Result.** The linear dependence on list size L is necessary in the logarithmic mistake bound for deterministic realizable transductive learning. With only L + 1 labels, a fixed countable class of dimension d forces at least (Ld/48) log ⌊T/d⌋ mistakes when ⌊T/d⌋ ≥ (L + 1)⁸. The same class forces at least min(T, Ld)/4 mistakes at every horizon.

**Original question and prior work.** [Hanneke and Shaeiri, ICML 2025](https://proceedings.mlr.press/v267/hanneke25b.html) established the upper bound in Lemma A.3 and asked in [Section 5](https://raw.githubusercontent.com/mlresearch/v267/main/assets/hanneke25b/hanneke25b.pdf) whether the factor L could be removed. [Ordinary online list classification](https://arxiv.org/abs/2303.15383) uses a different dimension. [List PAC learning and exact transduction](https://doi.org/10.5281/zenodo.21885814) and [oracle-efficient binary learning](https://arxiv.org/abs/2611.28757) concern different prediction models.

**Proof idea.** Forbid one pair of labels on every pair of coordinates. This keeps the dimension of a block equal to one. A random triangular array leaves enough coordinates on which any omitted label is still feasible, simultaneously for every sequence of omissions. Taking disjoint blocks and then d copies gives one countable class for all horizons.

**Scope.** The matching logarithmic bound requires a sufficiently long horizon. The proof does not give a computationally efficient construction or settle randomized expected errors, agnostic regret or PAC sample complexity.

**Verification.** An independent AI review checked the deterministic protocol, feasible prefixes, exact dimensions, probability estimates and the construction of a single class for all horizons. A second comparison confirmed the scope of the L + 1 label version. The review covered the final TeX source with SHA-256 `b0be5927649a36340ed067a34bc8ab1fc8817d15bb6ac93e73d384e1d979c33a`.

**Reproduction checks.** The two programs check 84 and 1,921 small arrays, including pair projections, realizable words, and comparisons with the exact minimax game. The 45 larger cases in the first program give lower bounds from a restricted game. The finite computations do not establish the probabilistic existence theorem.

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
python3 -I -B "$base/checks/cold_controls.py" > cold.txt
cmp "$base/checks/cold.txt" cold.txt
tectonic --untrusted --outdir "$out" "$base/paper.tex"
```
