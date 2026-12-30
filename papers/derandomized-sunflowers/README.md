# Derandomized sunflowers and a square-root lower bound for monotone real circuits

Jaime Nistal · [PDF](paper.pdf) · [LaTeX](paper.tex)

This paper and [Karthik Sheshadri’s contemporaneous work](https://arxiv.org/abs/2608.07611v2) both answer [Cavalar, Fabris, Mukhopadhyay, Srinivasan and Yehudayoff, §1.3, Question 1](https://arxiv.org/html/2611.23109v1#S1.SS3) for exact bounded independence. Both obtain the square-root exponent for randomized binary monotone Boolean circuits. Nistal’s Theorem 2 allows arbitrary coordinatewise-monotone real gates with up to √N inputs per gate. Neither result is about unrestricted circuits or the classical sunflower conjecture.

Three independent AI reviews passed on the proof trail, including a fresh exact final audit. This is a preprint, not human peer review or Lean formalization. The manuscript discloses the use of AI.

## Credit and scope · 30 December 2026

At width w, both papers establish the product-scale threshold and give an unbiased parity obstruction at independence 2w−1. For 0 < q ≤ 1/2, Nistal’s Proposition 7 also gives a biased obstruction with miss probability at least 1−q; together with the upper bound, 2w is the exact minimum when e⁻ʷ ≤ δ ≤ 1−q. Nistal’s Theorem 3 gives relative error on the probability of an accepting union of bounded-width cylinders over finite product spaces, not on its complement. Sheshadri’s Theorem 2 reaches error 2⁻ᵃʷ for every fixed a > 0 at independence 2w, with a spread constant depending on a; Theorem 5 proves additional lower bounds on the number of negations, including for half-clique. See [Sheshadri’s versioned text](https://arxiv.org/html/2608.07611v2) and [Nistal’s December 16 text](https://aixiv.online/html/2612.06097v1).

The [August arXiv v1](https://arxiv.org/abs/2608.07611v1) concerns quintic forms, not sunflowers. The sunflower v2 was submitted December 16 at 05:35:40 UTC. Our earliest verified public record is a [GitHub push at 19:16:57 UTC that day](https://github.com/n1stal/conjecture-lab/actions/runs/49882372613); [PR #116](https://github.com/n1stal/conjecture-lab/pull/116) then merged at 19:25:24 UTC. A submission timestamp is not a public-release timestamp. These records do not establish who saw either manuscript first, and we claim no exclusive priority for the shared results. This credit note does not change the [original PDF or TeX](https://github.com/n1stal/conjecture-lab/tree/af10cc2a189bec8624fc78208b017848ad4a829f/papers/derandomized-sunflowers).

| File | SHA-256 |
| --- | --- |
| paper.tex | `cf42a6fbbf440186c5c3f9532c6dca94b863c0309a2a93ca522396343078ce03` |
| paper.pdf | `39d907dd082bbba40d1cedfce7186c15a3b3014fe458f7d756702da2468ba0a7` |
