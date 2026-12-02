# Exact arithmetic in the double-star Cayley host problem

**Jaime Nistal, with OpenAI Codex (AI research and formalization).**

## The problem

Fokam Souop and Bitjoka, [Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós](https://arxiv.org/html/2611.38607v1), §9 Problem 1, ask whether the two arithmetic bounds for double stars coincide for all positive integers a,b. Their Theorem 6.8 verifies equality only for a,b≤150. We prove the full equality.

Write k=a+b. Define

    L_h(a,b)=h(2⌈k/h⌉−1+⌈a/h⌉+⌈b/h⌉),
    L_*(a,b)=min_{1≤h≤k−1} L_h(a,b),
    f(A,B)=min{3(A+B)−gcd(A,B),5max(A,B)},
    U(a,b)=min_{A≥a,B≥b} f(A,B).

These are exactly the source's definitions (Theorems 6.4 and 6.8). We show L_*=U for every a,b≥1. Both directions below are purely integral arithmetic.

## Proof that U≤L_*

Fix any h≥1. Set x=⌈a/h⌉, y=⌈b/h⌉ and z=⌈k/h⌉. The elementary ceiling inequalities show

    z=x+y or z=x+y−1.

If z=x+y, choose A=hx, B=hy. Then A≥a and B≥b, and gcd(A,B)≥h. Consequently,

    U(a,b) ≤ f(A,B)
           ≤ 3(A+B)−gcd(A,B)
           ≤ 3h(x+y)−h
            = h(2z−1+x+y)
            = L_h(a,b).

If z=x+y−1, the candidate simplifies to

    L_h(a,b)=3hz≥3k.

But U(a,b)≤f(a,b)≤3k−gcd(a,b)≤3k. Again U≤L_h. Since this holds for every admissible h, U≤L_*.

## Proof that L_*≤U

We prove that L_*(a,b)≤f(A,B) whenever A≥a and B≥b. First note the baseline candidate h=1 is admissible (as k≥2), and

    L_*(a,b)≤L_1(a,b)=3k−1.

For a fixed h>0, L_h is nondecreasing separately in a and b, since each ceiling in its formula is nondecreasing.

### First branch: 3(A+B)−gcd(A,B)

Put g=gcd(A,B)>0.

If g≤k−1, use the candidate h=g. Because g divides both A and B, their ceilings divide exactly:

    L_*(a,b)≤L_g(a,b)≤L_g(A,B)=3(A+B)−g.

If g≥k, positivity and divisibility give A≥g and B≥g. Therefore 3(A+B)−g≥5g≥5k≥3k−1≥L_*.

Thus L_* is at most the first branch of f(A,B).

### Second branch: 5max(A,B)

Put h=max(A,B). We have a,b≤h.

If h≤k−1, then h<k=a+b≤2h. Hence ⌈a/h⌉=⌈b/h⌉=1 and ⌈k/h⌉=2, giving L_h(a,b)=5h and L_*≤5h.

If h≥k, use the baseline 3k−1≤5h.

Thus L_* is also at most the second branch. Taking the minimum establishes L_*≤f(A,B) for every allowed pair, and taking the minimum over A,B gives L_*≤U.

Combining the two directions completes the proof of Problem 1.

## Consequence for minimum Cayley hosts

The source's Theorems 6.4 and 6.1 (together with monotonicity under induced subgraphs, used in Theorem 6.8) give

    L_*(a,b) ≤ η(D_{a,b}) ≤ U(a,b).

The proved arithmetic equality therefore determines the exact least order of an abelian Cayley graph containing any double star D_{a,b} as an induced subgraph, for all positive a,b. The group-theoretic bounds are credited to Fokam Souop and Bitjoka and are not claimed as new proofs here. We formally verify the entire open arithmetic Problem 1, not a separate formalization of those existing Cayley-host theorems.

## Formal verification

`Solution.lean` defines ceiling division as (n+h−1)/h on naturals, and both minima using the least natural with the corresponding exact witness. The selected theorem `DoubleStarBounds.rounded_bounds_equal` proves the equality for arbitrary positive a,b. The proof has no omitted lemmas or numerical cutoffs. Its only axioms are the standard `propext`, `Classical.choice`, and `Quot.sound`.

## Reference

R. Fokam Souop and L. Bitjoka, *Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós*, arXiv:2611.38607v1, §6 Theorems 6.1, 6.4, 6.8; §9 Problem 1.
