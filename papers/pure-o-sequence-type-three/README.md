# A type-three counterexample to log-concavity of ternary pure O-sequences

Jaime Nistal · 29 December 2026 · Commutative algebra

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Independent witness and family checks](verify_independent.py) · [Expected output](checks.txt) · [File checksums](SHA256SUMS)

**Result.** Three monomials of degree 34 in three variables have a divisor-count sequence that is not log-concave. At degrees 24, 25 and 26 the counts are 122, 111 and 101: 111² = 12,321, whereas 122 × 101 = 12,322. This settles the remaining codimension-three, type-three case of Zanello’s pure O-sequence classification. Removing any one generator makes the entire sequence log-concave. No minimality of degree 34 is asserted.

**The three generators.** In exponent-vector notation they are (14,10,10), (6,7,21) and (4,4,26). The proof also gives arbitrarily long runs of arbitrarily large additive failures for every fixed codimension and type admitting failure. For three variables and each fixed type ≥ 3, a positive fraction of uniformly sampled generator sets have such runs of linear length and quadratic defect in the socle degree. This density statement is not about distinct Hilbert vectors or higher codimensions.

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

**Disclosure.** AI-authored under Jaime Nistal’s research direction. Three independent AI reviewers checked the arguments and their scope. This preprint is not human peer-reviewed or Lean-formalized.
