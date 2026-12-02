# Sun's adjacent-product power-plus-one conjecture

**Main result:** Zhi-Wei Sun, *On permutations of {1,…,n} and related
topics*, arXiv:1811.10503v6, Conjecture 4.8(i), is true: for every n>1,
there is a permutation of 1,…,n whose adjacent-product sum is one more
than a power of two.

**Stronger theorem:** for each n≥6 the set of attainable sums is exactly
the full integer interval
\[
\left[\left\lfloor\frac{n^3+2n}{6}\right\rfloor,
\frac{2n^3+3n^2-11n+6}{6}\right].
\]
We also prove the uniqueness half of the separate Conjecture 4.8(ii):
among permutations ending in n there is at most one attainable
power of two. We do not claim its existence half.

## The gapless interval

Let S(π)=∑π_iπ_{i+1}. Define C_n to be the set of sums of
permutations with endpoints (n−1,n), A_n those with endpoints (1,n),
and B_n those with endpoints (1,2). Reversal leaves S invariant.
Complement every label x to n+1−x. For endpoints a,b the sum changes
by (n+1)(a+b−n−1), by expanding and using ∑π_i=n(n+1)/2.
Thus B_n=C_n+(n+1)(n−2).

Write N=n+1 and s_n=(n+1)(n−2). The following inclusions are actual
constructions by reversing if necessary and appending the new label N:
\[
\begin{aligned}
 C_N&\supseteq(A_n+N)\cup(C_n+N(N-2)),\\
 A_N&\supseteq(B_n+2N)\cup(A_n+N(N-1))\\
 &=(C_n+N(N-1))\cup(A_n+N(N-1)).
\end{aligned}
\]
For example reverse an A_n path and append N next to 1, to get a
C_N path. Reverse C_n and append N next to n−1 for the other branch.
B_n appended at its endpoint 2 and A_n appended at endpoint n
give the A_N branches. All four permutation and endpoint conditions
are verified in Lean.

At n=9 there are explicit permutations for every integer in
[124,198] in C_9 and [160,230] in A_9; Base.lean lists the witnesses
and checks their exact integer sums, membership, and endpoints.
Suppose [c,d]⊆C_n and [a,b]⊆A_n. Define new endpoints
\[
c'=a+N,\quad d'=d+N(N-2),\quad a'=c+N(N-1),\quad b'=b+N(N-1).
\]
The following invariants hold at n=9 and are preserved:
\[
\begin{gathered}
c>0,\quad n(n-1)-2\le2(a-c)\le n(n-1),\\
0\le b-d\le n(n-2),\quad d-c\ge s_n-1,\quad 2c\le d+s_n.
\end{gathered}
\]
Indeed put L=a−c,H=b−d,W=d−c. Then
L'=N(N−2)−L, H'=H+N,
W'=W+N(N−3)−L, so the two-sided bound for L and both bounds for H
follow directly. The width grows by at least n(n−1)/2−2≥2n
for n≥9, which exceeds the growth in s_n. The margin d+s_n−2c
grows by n²−3−2L≥n−3. These are exact integer inequalities.
They imply each pair of shifted intervals above overlaps or is
adjacent, has ordered endpoints, and therefore covers all integers
from c' through d' and a' through b'. In particular C_n and
B_n=C_n+s_n cover [c,d+s_n]. Induction proves the assertion for
each n≥9.

The explicit endpoints are obtained from the four recurrences:
6c=n³+2n−3(n mod 2),
6d=2n³−3n²−5n+18,
6a=n³+3n²−n−3−3((n+1) mod 2), and 3b=n(n²−1)−30.
Consequently [c,d+s_n] is exactly the interval displayed above.
SmallIntervals gives explicit witnesses for every integer in the
same claimed interval for n=6,7,8.

Since c>0 and d+s_n≥2c, choose the least power of two at least c.
It is less than 2c unless c=1; adding one gives an integer in
[c,2c] (also when c=1). By the interval property it is an
adjacent-product sum. For n=2,…,8 concrete permutations are checked
in Base.lean. This proves all of Conjecture 4.8(i).

## Extremal converse

The exact extrema themselves are known; see Chen et al,
*From a Voucher Puzzle to Extremal Sums of Adjacent Products*,
arXiv:2606.16775, §6, and cited earlier results. We give an elementary
self-contained proof of both inequalities to verify the exact
stronger spectrum.

Pad a permutation π by 0 on either side, giving a closed walk
x=(0,π_1,…,π_n,0) with n+1 edges. Its adjacent-product sum is unchanged.
Let D=∑|x_i−x_{i+1}| and E=∑|x_i+x_{i+1}−n|.
The first variation D≥2n because the walk visits n. Every edge has
positive integer distance d, hence d²≥3d−2 (true for d=1,2 and
larger). Thus Σ(x_i−x_{i+1})²≥4n−2. Expanding the squares,
2S=2Σ_{j=1}^n j²−Σ(x_i−x_{i+1})², yields the stated maximum.

For the second variation, along any list segment with endpoints
a,b, the sum of |x_i+x_{i+1}−n| is at least |a−b| if its edge
count is even and at least |a+b−n| if its edge count is odd.
This follows by induction and the triangle inequality. If n is even
the entire padded list has odd edge count and E≥n. If n is odd,
split at the vertex floor(n/2). Each of the two segments contributes
at least floor(n/2), independently of its parity. Hence in all cases
E≥n−(n mod 2). Since |d|²≥|d| for integers, expansion gives
\[
2S\ge\frac{n(n^2-1)}3+n-(n\bmod2)
=\frac{n^3+2n-3(n\bmod2)}3.
\]
This is exactly the stated minimum. Variation and Extremal verify
the parity triangle argument, square identities, permutation sums,
and final arithmetic.

## At most one power when the last term is n

For an unpadded permutation starting at a≥1 and ending at n,
its absolute difference variation is at least a+n−2, since it
visits 1. With n−1 edges, the square sum is at least 3a+n−4.
The squared-difference expansion now includes the endpoints:
2S=2Σj²−a²−n²−Σdiff². Because a²+3a−4≥0,
S≤n(n²−1)/3. The unrestricted lower bound already shown is
strictly greater than half this endpoint upper bound for n≥2.
Thus two different powers of two cannot both occur. This establishes
uniqueness **if** such a power exists, but does not establish
Conjecture 4.8(ii)'s existence requirement.

All selected theorems use the literal list permutation of 1,…,n
and the adjacent-product sum written independently as zipWith
against the tail. The full all-n argument is not a finite search.
