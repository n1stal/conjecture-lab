# Castaño-Bernard–Luca's eventual monotonicity conjecture is false

**Jaime Nistal; mathematical research and formalization by OpenAI Codex agents.**

## Statement

In *On Petersson's partition limit formula*, International Journal of Number Theory **17** (2021), 1365–1378 ([DOI](https://doi.org/10.1142/S1793042121500408), [arXiv:2011.14601v1](https://arxiv.org/abs/2011.14601v1)), Carlos Castaño-Bernard and Florian Luca pose Conjecture 1 in Section 4. For a subset \(A\) of the positive integers, let \(p_A^{(k)}(n)\) denote the coefficients of
\[
(1-q)^k\prod_{a\in A}(1-q^a)^{-1}.
\]
They use the Bateman–Erdős property \(P_j\): \(A\) has cardinality greater than \(j\), and deleting any \(j\) elements leaves a set of greatest common divisor one. Their conjecture asserts that if \(A\) has \(P_{k+1},P_{k+2},\ldots\), then
\[
\rho_A^{(k)}(n)=\frac{p_A^{(k+1)}(n)}{p_A^{(k)}(n)}
\]
is eventually strictly decreasing.

We disprove the conjecture already for \(k=0\). There exists an infinite \(A\) containing 1 and satisfying every \(P_j\), but its ordinary restricted partition count \(p_A(n)\) fails even non-strict log-concavity at arbitrarily large indices. This concerns the auxiliary conjecture in Section 4, not Petersson's established limit formula or the separate Grosswald conjecture.

The proof constructs an infinite sequence of separated blocks of consecutive integers. Each new block creates a late, strict log-convexity witness without altering previous witnesses.

## 1. Finite restricted partitions and their differences

Let \(W\) be a finite set of distinct integers at least 2, and allow unlimited copies of 1 as well as the parts in \(W\). Denote this count by \(P_W(z)\), with value zero for negative integer \(z\). If \(d=|W|\), the multiplicities at weights in \(W\) determine the number of ones uniquely. Hence
\[
P_W(z)\le(z+1)^d\qquad(z\ge0).
\tag{1}
\]
Conversely, if \(z\ge v\sum_{w\in W}w\), every choice of the \(d\) multiplicities from \(\{0,\dots,v\}\) is valid. Thus
\[
P_W(z)\ge(v+1)^d.
\tag{2}
\]

Choose distinct \(a,b\in W\), and put \(L=ab\). For any integer \(z\), partitioning according to whether the multiplicity of \(a\) is zero gives
\[
P_W(z)-P_W(z-a)=P_{W\setminus\{a\}}(z).
\]
Telescoping yields the exact identity
\[
\Delta_L P_W(z):=P_W(z)-P_W(z-L)
 =\sum_{j=0}^{b-1}P_{W\setminus\{a\}}(z-ja).
\tag{3}
\]
Every summand is nonnegative. In particular, for \(z\ge0\),
\[
0\le\Delta_L P_W(z)\le b(z+1)^{d-1},
\qquad
\Delta_L P_W(z)\ge P_{W\setminus\{a\}}(z).
\tag{4}
\]
Removing \(b\) in the same manner from each term of (3) proves \(\Delta_L^2 P_W(z)\ge0\) at every integer \(z\).

Define \(Q_W(y)=\sum_{j=0}^y P_W(j)\) for \(y\ge0\), and zero otherwise. This is the same partition count with one extra distinguished weight of size 1. Therefore
\[
\Delta_L Q_W(y)=\sum_{j=0}^{L-1}P_W(y-j),
\]
and
\[
\Delta_L^2 Q_W(x+L)=\sum_{j=0}^{L-1}\Delta_L P_W(x+L-j)
\ge P_{W\setminus\{a\}}(x+L).
\tag{5}
\]
The last inequality follows from (4) for the term \(j=0\); all others are nonnegative.

## 2. Insert a new block

Take an integer \(M>\sum W\) and adjoin the block
\[
B_M=\{M,M+1,\dots,2M-1\}.
\]
For \(z<2M\), a partition uses at most one part from this new block. If it uses such a part, summing its possible sizes gives the cumulative old count. Thus
\[
P_{W\cup B_M}(z)=P_W(z)+Q_W(z-M)\qquad(z<2M).
\tag{6}
\]

For arbitrarily large integer \(t\), set
\[
D=L\left(1+\sum_{w\in W}w\right),
\qquad u=t^d,\quad v=t^{d-1},\quad M=Du,\quad x=Dv,\quad n=M+x.
\]
Here \(d\ge2\). Choose \(t\ge3\); then \(M=tx\), \(x\ge L\), and \(n+L=M+x+L<2M\). Also \(n-L\ge M\). Thus (6) applies at all three indices \(n-L,n,n+L\).

Write \(F=P_{W\cup B_M}(n)\), with first differences
\[
e=P_{W\cup B_M}(n+L)-F,
\qquad f=F-P_{W\cup B_M}(n-L).
\]
Both are nonnegative by (3) and the cumulative difference formula. By (2), \(F\ge u^d\). The second difference of the old count is nonnegative, and (5)–(6) and (2) give
\[
e-f\ge P_{W\setminus\{a\}}(x+L)\ge v^{d-1}.
\tag{7}
\]

We now bound both first differences from above. Since \(v\le u\) and \(L\le D\),
\[
n+L+1\le(3D+1)u,
\qquad x+L+1\le(2D+1)v.
\]
Using (1), (4), and \(\Delta_L Q_W(y)\le L(y+1)^d\), both \(e\) and \(f\) are bounded by
\[
C u^{d-1},
\qquad C=L\left((3D+1)^{d-1}+(2D+1)^d\right),
\]
because \(v^d=u^{d-1}\). This constant is independent of \(t\).

Now choose \(t>C^2\). Since \(u=tv\), we have the exact identity
\[
u^d v^{d-1}=t\left(u^{d-1}\right)^2.
\]
Consequently
\[
F(e-f)\ge u^d v^{d-1}
> C^2\left(u^{d-1}\right)^2\ge ef.
\]
Finally,
\[
\begin{aligned}
P_{W\cup B_M}(n-L)P_{W\cup B_M}(n+L)-P_{W\cup B_M}(n)^2
&=(F-f)(F+e)-F^2\\
&=F(e-f)-ef>0.
\end{aligned}
\tag{8}
\]
The index \(n-L\) can be made larger than any given bound merely by increasing \(t\). This is an exact integer inequality, not an asymptotic numerical estimate.

## 3. Form a single infinite set

Start from \(W_0=\{2,3\}\). Recursively use the preceding construction to choose a block \(B_{M_i}\) and a witness \(n_i,L_i\), taking \(n_i-L_i\ge i\), and define \(W_{i+1}=W_i\cup B_{M_i}\).

Since \(M_i>\sum W_i\), all new weights exceed the old ones. Each witness uses only parts of size at most \(n_i+L_i<2M_i\); every later block starts strictly above the largest part of \(W_{i+1}\), which is \(2M_i-1\). Thus the witness (8) is preserved in the infinite union
\[
A=\{1\}\cup\bigcup_{i\ge0} W_i.
\]

All weights are positive. The blocks are disjoint, their starting points are unbounded, and each has at least two consecutive integers. Thus \(A\) is infinite, and after deleting any finite set of elements, some consecutive pair remains. Any common divisor of the surviving elements must divide the difference of that pair, namely 1. Hence every property \(P_j\) holds.

## 4. Contradiction to eventual log-concavity and monotonicity

The ordinary partition count \(p_A(n)\) is strictly positive for every \(n\), because \(1\in A\).

Suppose it were eventually non-strictly log-concave. Then for all sufficiently large \(n\) the adjacent ratios \(p_A(n+1)/p_A(n)\) would be nonincreasing. By multiplying the \(L\) ratios on either side of a midpoint, whenever the entire interval is sufficiently late we would have
\[
p_A(n-L)p_A(n+L)\le p_A(n)^2.
\]
But the persistent witnesses (8) violate exactly this inequality and have arbitrarily large left endpoints. Contradiction.

Finally,
\[
\rho_A^{(0)}(n)=1-\frac{p_A(n-1)}{p_A(n)},
\]
where \(p_A(-1)=0\). Since all denominators are positive, strict decrease from \(n\) to \(n+1\) is equivalent to strict adjacent log-concavity at \(n\). Thus \(\rho_A^{(0)}\) cannot be eventually strictly decreasing. The constructed single set \(A\) satisfies the full hypotheses of Conjecture 1 at \(k=0\), so the universal conjecture is false.

## Formalization

The Lean proof implements ordinary restricted partition counts by multiplicity recursion with the residual filled uniquely by ones. All finite difference identities, bounds, block insertion, explicit arithmetic witness, infinite stage construction, persistence, finite-deletion gcd condition and rational-ratio equivalence are formalized. No analytic asymptotic estimate, finite numerical assumption, or unproved conjecture is used. The result has not been human peer reviewed.
