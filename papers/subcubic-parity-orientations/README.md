# Deterministic Parity-Constrained Acyclic Orientations of Subcubic Graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** For a simple graph of maximum degree three and any set T of vertices, a deterministic polynomial-time algorithm finds an acyclic orientation whose odd-indegree vertices are exactly T, or reports that no such orientation exists. The proof reduces the existing randomized determinant criterion to linear matroid parity over the binary field.

**Original question and prior work.** [Gravier, Petiteau and Sivignon, Conclusion and Figure 10](https://arxiv.org/pdf/2504.20935v2#page=10) identify the cubic case with arbitrary T as open. Their [later paper](https://arxiv.org/abs/2603.09475v1) covers other graph classes. The argument uses [Faller’s apex reduction, Proposition 1.15](https://egres.elte.hu/tr/egres-12-07.pdf), the [Szegedy–Szegedy determinant criterion](https://doi.org/10.1007/s00493-006-0020-3) and [Iwata and Kobayashi’s matroid parity algorithm](https://arxiv.org/abs/1905.13371). The result leaves the general graph problem and the partially directed variant outside its scope.

**Review.** An independent AI reviewer checked the complete final source, the rank-two reduction, the use of characteristic two and the construction by deleting sinks. A separate reviewer examined the diagnostic script in isolation. The reviewed TeX source has SHA-256 `c4fbebe232860be2e15a41c24c58c73b9a9bb1f859572e0134a2798838c5c209`.

**Scope of the checks.** The script reproduced 26,975 comparisons with exhaustive search and 666 exact Pfaffian checks. Its seeded generator samples only bipartite graphs in the even-order random trials. The bit masks restrict the test to small examples. The script tests the criterion and does not implement the polynomial-time algorithm.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. [Chaoliang Tang’s research page](https://chaoliangtang.github.io/minimalistic/) describes joint work with Matthieu Petiteau and Stéphan Thomassé on the cubic case. The [November 2026 thesis abstract](https://g-scop.grenoble-inp.fr/fr/recherche/soutenance-de-these-de-matthieu-petiteau-oc-mardi-03-novembre-2026-a-9h00-a-linstitut-fourier-et-en-visio) was available to the reviewers. They could not inspect the full thesis. We make no priority claim over that work.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Node.js 26.13.1. The first line supplies the output function used by the script.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
{ printf '%s\n' 'const text=(...xs)=>console.log(...xs);'; cat checks/check.js; } |
  node --permission --no-addons --disallow-code-generation-from-strings - > build/result.txt
cmp checks/result.txt build/result.txt
```
