# Sumset multiplicity limit: a negative answer to Question 4

Source: [Awan et al., arXiv:2611.07303v1, §5.2 Question 4](https://arxiv.org/html/2611.07303v1).

For $h=2,\ k=3,\ \sigma=1$, the proposed normalized count
$\nu_q(q)/q^2$ has no real limit. The strict asymptotic separation is
at least $3/4$ along large multiples of six and at most $2/3$ on
integers not divisible by three. See [the written proof](PROOF.md).

Lean theorem: Awan.question4_no_limit in Solution.lean.
The shared source-count model is in AwanDefs.lean and the explicit
counting argument in AwanCounting.lean. The selected theorem has
only the three standard axioms; no solution placeholders.
