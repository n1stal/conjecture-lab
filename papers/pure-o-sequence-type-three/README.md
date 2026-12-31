# Long runs of log-concavity failures in pure O-sequences

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Commutative algebra

[Revised paper](paper.pdf) · [LaTeX source](paper.tex) · [Original edition](https://github.com/n1stal/conjecture-lab/tree/f9fe24775c5281f9eb659c0a1582849ecf723a1f/papers/pure-o-sequence-type-three) · [Checksums](SHA256SUMS)

**Credit correction, 31 December 2026.** The first edition incorrectly presented the ternary type-three case as missing. [Theorem B of estirner](https://github.com/estirner/pure-o-sequence-log-concavity/tree/1e70027ef9bdb1e1c5acc4f8efccde7761b3fd8e) already covers all degrees from 34 and gives the same three consecutive ranks. See also [Gadagkar’s classification](https://aixiv.online/abs/2612.03491v4). Dilation of that earlier construction suggests the ternary refinements, and Zanello’s Theorem 8 supplies a similar starting point in higher codimension. We withdraw the priority claim.

**Result.** In every codimension and type admitting a log-concavity failure, a run of consecutive failures can be arbitrarily long with every additive defect arbitrarily large. For each fixed ternary type at least three, a positive fraction of generator sets have a run of length linear in the socle degree with quadratic defects. The sampling statement concerns generator sets, not distinct Hilbert vectors. This is a quantitative refinement of the known classification.

**Alternative degree-34 example.** The three exponent vectors are (14,10,10), (6,7,21) and (4,4,26). The ranks in degrees 24–26 are 122, 111 and 101. The defect is 122 × 101 − 111² = 1. No minimality is asserted.

**What was already known.** [Zanello, Lemma 3, Theorem 8 and Question 9(3)](https://arxiv.org/abs/2210.09447) supplied the determinant device, several negative cases, and the threshold question. AlphaProof Nexus [P5](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/AICollaborator/AlgebraicGeometry/hilbert_functions_5.lean) gives the positive ternary type-two case. Its [P7](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/AICollaborator/AlgebraicGeometry/hilbert_functions_7.lean) families, padded with pure powers on distinct fresh variables, give all types ≥ r+2 in exact codimension r ≥ 3. Combined with Zanello, this already determines the threshold in higher codimensions. [P8](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/AICollaborator/AlgebraicGeometry/hilbert_functions_8.lean) proves existence of an eventual threshold. [Brahimi Mahdi Tahar](https://www.academia.edu/179277886/Pure_O_Sequences_in_Co_dimension_Three) gives a later exposition. The type-three counterexample is compatible with [Boyle’s unimodality theorem](https://doi.org/10.1215/ijm/1441790389). No general priority claim is made.

**Reproduce.** In the paper directory, run the following in a POSIX shell with ordinary Python 3 (do not use `-O`, which disables assertions). The last checker independently computes the full degree-34 example by both enumeration and inclusion–exclusion, tests each two-generator deletion, and exercises the padding and family bounds. Finite tests are controls; the parameter-uniform statements rely on the proof.

```sh
sha256sum -c SHA256SUMS
for f in verify_small.py verify_runs.py verify_high.py verify_independent.py; do
  echo "--- $f ---"
  python3 "$f" || exit 1
done > observed.txt
cmp observed.txt checks.txt
```

**Review and disclosure.** Independent AI review checked the corrected manuscript and the final prior-work attribution. A separate reviewer checked the ranks, defects, type, codimension and sampling argument. All four Python checks reproduced the stored output. The revised source has SHA-256 `0b4ebe9881e0892bd4eaec74bec3adbc504ee1daf9c6543dc5c43527bbbbe47f`. AI systems developed and drafted the work under the research direction of Jaime Nistal. Codex prepared the correction. This preprint has no human peer review or Lean formalization.

Build the PDF with `SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted paper.tex` using Tectonic 0.17.0. The updated credits leave the theorems and proofs unchanged.
