# Brenti's Hilbert-polynomial conjecture for principal Schur specializations

**Theorem.** Let \(\lambda\) be a partition of \(d\ge7\). Then the polynomial
\[
P_\lambda(x)=s_\lambda(\underbrace{1,\ldots,1}_{x+1},0,\ldots)
\]
is a Hilbert polynomial of a standard graded algebra if and only if
\(\lambda_1+\lambda_2\ge4\), with missing parts taken to be zero.

This is Conjecture 5.7 of Francesco Brenti, *Hilbert Polynomials in Combinatorics*, J. Algebraic Combin. **7** (1998), 127–156, p. 154, DOI [10.1023/A:1008656320759](https://doi.org/10.1023/A:1008656320759). The classical algebraic characterization of the set of Hilbert polynomials is used exactly as stated in his Theorem 2.5, p. 131. The new proof is combinatorial and verifies both directions for all partitions, rather than checking a bounded range.

## 1. Polynomial and numerical criterion

Write \(B_j(s)=\binom{x+j+s}{j}\) as a rational polynomial. Standardizing a semistandard tableau (sort entries increasingly, breaking ties by decreasing row and then increasing column) yields a standard tableau \(T\) together with a weakly increasing sequence of \(d\) labels, with a strict increase at each descent of \(T\). Subtracting the number of preceding descents turns this into a weak sequence of letters from an alphabet smaller by the descent count. Hence
\[
 P_\lambda=\sum_{T\in\mathrm{SYT}(\lambda)} B_d(-\operatorname{des}(T)).
\]
In particular the polynomial has degree \(d\) and takes integer values on every integer. The full tableau equivalence and evaluation at every natural argument, integer-valuedness, and exact degree are verified in Lean using Mathlib's YoungDiagram and SemistandardYoungTableau.

Macaulay's characterization (Brenti, Thm. 2.5) says that a degree \(j\) integer-valued rational polynomial is Hilbert exactly when it has the expansion
\[
\sum_{i=0}^j\left(B_{i+1}(-1)-B_{i+1}(-m_i-1)\right),\qquad
m_0\ge m_1\ge\cdots\ge m_j\ge0.
\]
Set \(C_j(a)=\sum_{i=0}^{a-1}B_j(-i)\). Pascal's rule gives
\[
P=C_j(a)+R(x-a),\qquad R(x)=P(x+a)-C_j(a)(x+a),
\]
where \(a\) is the top Macaulay parameter and \(R\) has degree at most \(j-1\). The representation is admissible exactly when \(a\ge0\) and the recursively remaining polynomial is admissible. Indeed taking \(a=m_j\), writing \(m_i=a+(m_i-a)\), and telescoping each binomial difference gives
\(\sum_{i=0}^j (B_{i+1}(-1)-B_{i+1}(-a-1))=C_j(a)\).
The remaining parameters are \(m_i-a\); conversely append \(a\) to all residual parameters. Constants are admissible precisely when they are nonnegative integers.

## 2. A signed-binomial criterion

The following sufficient criterion is useful because the ordinary residual polynomials can have signed expansions. The residual induction is adapted from A.B. Levin, *On the set of Hilbert polynomials*, Bull. Austral. Math. Soc. **64** (2001), DOI [10.1017/S0004972700039952](https://doi.org/10.1017/S0004972700039952). Specifically, Theorems 3.1 and 3.2 of Levin use the same signed-shift residual induction with mass at least 38, a strict weight inequality, and a bound on negative shifts. We use a more restrictive threshold of 60 and a bound on all shifts, but permit equality in the weight inequality. The variant is proved directly for formal verification. The new contribution claimed here is the application to principal Schur specializations, including the tableau-count and boundary-shape arguments, not the signed-binomial mechanism itself.

Suppose
\[
P=\sum_{i\in I}B_j(s_i)-\sum_{k\in J}B_j(t_k),\qquad 0\le s_i,t_k\le M.
\]
Let \(a=|I|-|J|\), \(N=|J|\), and let \(W_P=\sum_i s_i\), \(W_N=\sum_k t_k\). If
\[
a\ge60,\quad W_P\ge W_N,\quad N\le2a,\quad M^2\le9a,
\]
then \(P\) is Hilbert. To see this, pass to the residual \(P(x+a)-C_j(a)(x+a)\). Pascal differences give positive shifts \(a+r+1\) for \(0\le r<s_i\), plus triangular shifts \(a-r\) for \(0\le r<u<a\), and negative shifts \(a+r+1\) for \(0\le r<t_k\). Its new mass is
\[
A=\frac{a(a-1)}2+W_P-W_N,
\]
its maximum shift is at most \(a+M\), and its negative count is \(W_N\le NM\). The difference of weights is at least
\[
a(W_P-W_N)+\frac{a(a-1)(a+1)}3-NM^2.
\]
The lower bound is nonnegative: \(NM^2\le18a^2\), while \(a(a^2-1)/3\ge18a^2\) for \(a\ge60\).
Moreover \(2M<a\) because \(4M^2\le36a<a^2\), so \(NM\le a(a-1)\le2A\). Also \((a+M)^2\le4a^2\le9a(a-1)/2\le9A\), and \(A\ge60\). The criterion is preserved at each step, proving the claim by induction on degree.

A slightly sharper version of the weight estimate for the first residual bounds the negative weight by
\[
aW_N+N\binom{M+1}{2}.
\]
This follows by summing \(1+\cdots+t_k\le\binom{M+1}{2}\), and will be used for the small exceptional shapes.

## 3. Applying the criterion to descents

Write \(m=f^\lambda=|\mathrm{SYT}(\lambda)|\), \(D=d-\lambda_1\), and list the descents as \(u_0,\ldots,u_{m-1}\). Each descent has a distinct following cell outside the first row, so \(u_i\le D\). Assume \(m\ge16\) and \(m\ge4D+2\). The first residual subtracts \(C_d(m)\) after shifting by \(m\). Its positive shifts are \(m-r\), \(0\le r<i<m\); its negative shifts are the same \(m-r\), \(0\le r<u_i\). Thus
\[
T=\binom m2,\quad W=\frac{m(m-1)(m+1)}3,\quad
N=\sum_i u_i,\quad S=\sum_i (mu_i-\binom{u_i}{2}).
\]
The net mass is \(a=T-N\), and maximum shift at most \(m\). Since \(N\le mD\) and \(4D\le m-2\), \(4a\ge m^2\), in particular \(a\ge64\), \(N\le2a\), and \(m^2\le9a\). Also \(S\le mN\le m^2D\le W\). The signed criterion applies. This proves Hilbertness for every shape satisfying these tableau-count inequalities.

For a single row the polynomial is \(B_d(0)\), itself admissible. For a near-row \((d-1,1)\), there are \(m=d-1\ge6\) tableaux, each with exactly one descent. Thus \(N=m\), \(S=m^2\), \(a=T-m\). A second residual has mass \(A=\binom a2+W-m^2\), negative count \(m^2\), maximum shift at most \(a+m\), and weight difference at least \(a(W-m^2)+a(a^2-1)/3-m^3\). For \(m\ge6\), \(a\ge9\), \(a\ge3m/2\), \(W-m^2\ge34\), and elementary multiplication yields \(A\ge60\), \(m^2\le2A\), \((a+m)^2\le9A\), \(a(a^2-1)/3\ge m^3\). So this case is also Hilbert.

## 4. A uniform tableau-count lower bound

Let \(D'=d-\ell(\lambda)\) count cells outside the first column. We prove
\[
 2f^\lambda\ge d(d-3)\quad(d\ge9,\ D\ge2,\ D'\ge2).
\]
The base sizes 9,10 have minimum tableau counts 27,35 respectively among these shapes; these are exact finite consequences of the corner recurrence \(f^\lambda=\sum_c f^{\lambda-c}\), starting with \(f^\varnothing=1\). The Lean proof includes a complete partition enumeration and memoized recursive count certificates, not unchecked executable enumeration.

For \(d\ge11\), if \(D=2\), the last cell of the top row is a corner because the top row is longer than the number of cells outside it. There is also an outside corner. Deleting the top corner leaves \(D=2\), with \(D'\ge2\) (the first row alone ensures \(D'\ge d-3\) before deletion). Deleting the other corner leaves a near-row of size \(d-1\), with \(d-2\) tableaux. The sum of the induction bound and \(d-2\) gives \(d(d-3)/2\). The case \(D'=2\) follows by transposition. If both defects are at least 3 and there are at least two corners, deleting either retains both defects at least 2, and two induction bounds at size \(d-1\) suffice.

If there is a unique corner, the diagram is a rectangle: every cell is weakly up-and-left of that corner, and the lower-set condition forces the entire rectangle. Its height and width are at least 2, so each defect is at least half its size, in particular at least 4. Removing the corner yields two distinct corners, directly above and directly left of the removed one. Removing either of these leaves size \(d-2\) and both defects at least 2. The two bounds sum to at least \((d-2)(d-5)\), which is at least \(d(d-3)/2\) for \(d\ge11\).

For \(d\ge10\) and both defects at least 2, we have \(\lambda_1\ge2\), hence \(D\le d-2\). Since \(d(d-3)/2\ge4(d-2)+2\) for \(d\ge10\), the criterion of section 3 applies to every such shape.

## 5. The finitely many small positive shapes

For sizes 7,8,9, exact corner counts show all shapes with \(D,D'\ge2\) already satisfy the same criterion except the eleven below. Each listed descent histogram is established by exact corner recursion, tracking also the row of the last cell: on appending a corner in row \(r\), increase the descent count precisely when the previous tableau is nonempty and its last row is smaller than \(r\). Thus the numbers are exact combinatorial counts.

For these eleven shapes the second-residual criterion holds: \(N\le T\), \(S\le W\), \(A=\binom a2+W-S\ge60\), \(S\le2A\), \((a+m)^2\le9A\), and \(N\binom{m+1}2\le a(a^2-1)/3\). The latter ensures nonnegative weight using the sharper estimate in section 2. This proves the finite boundary cases without computing enormous full Macaulay parameter sequences.

| Shape | Descent count : frequency | m | a | A |
| --- | --- | ---: | ---: | ---: |
| (5, 2) | 1:4, 2:10 | 14 | 67 | 2795 |
| (5, 1, 1) | 2:15 | 15 | 75 | 3460 |
| (4, 3) | 1:2, 2:8, 3:4 | 14 | 61 | 2340 |
| (3, 1, 1, 1, 1) | 4:15 | 15 | 45 | 1300 |
| (2, 2, 2, 1) | 3:4, 4:8, 5:2 | 14 | 37 | 900 |
| (2, 2, 1, 1, 1) | 4:10, 5:4 | 14 | 31 | 635 |
| (4, 4) | 1:1, 2:6, 3:6, 4:1 | 14 | 56 | 1990 |
| (3, 1, 1, 1, 1, 1) | 5:21 | 21 | 105 | 6545 |
| (2, 2, 2, 2) | 3:1, 4:6, 5:6, 6:1 | 14 | 28 | 520 |
| (2, 2, 1, 1, 1, 1) | 5:15, 6:5 | 20 | 85 | 4355 |
| (2, 2, 1, 1, 1, 1, 1) | 6:21, 7:6 | 27 | 183 | 19110 |

## 6. Negative cases and equivalence to the source criterion

If \(D'=0\), the diagram is a single column. Its unique standard tableau has \(d-1\) descents. If \(D'=1\), it is the transpose of a near-row and has \(d-1\) standard tableaux, each with \(d-2\) descents: all consecutive ranks descend except the transition into the unique cell outside the first column.

For any descent-list polynomial, the coefficient of \(x^d\) forces the first canonical term count to equal \(m\). The coefficient of \(x^{d-1}\) in the first residual is
\[
 \frac{\binom m2-\sum_i u_i}{(d-1)!}.
\]
In either column case this is negative, which is impossible for a recursively admissible residual. Thus neither shape can be Hilbert.

Finally, for \(d\ge7\), having at least two cells outside the first column is equivalent to \(\lambda_1+\lambda_2\ge4\): if the first row has length at least 3 and there is any second row, or both first rows have length at least 2, the implication is immediate; the only one-row case with length at most 3 is excluded by \(d\ge7\). Conversely when only one outside-column cell exists the shape is a near-column, and when none exists it is a column. Thus the positive and negative cases complete the original conjecture.

## Scope, prior work, and verification

The theorem uses the exact classical numerical characterization in Brenti's own Theorem 2.5 as a published external theorem. The Lean formalization checks the corresponding Macaulay statement without assumptions, verifies the principal specialization against actual Mathlib semistandard tableaux at every nonnegative evaluation, and verifies the integer-valuedness and degree hypotheses of Theorem 2.5. It does not claim a new formalization of the classical theorem on standard graded algebras.

Brenti had checked the conjecture through size 12 and proved the one-row and one-column cases. Levin's 2001 paper supplies signed-binomial sufficient criteria and resolves Brenti's chromatic conjecture and related problems; the exact Schur classification is not asserted in it. Searches of the exact title, conjecture number, Schur principal specialization and Hilbert polynomial terminology, and current AI mathematics indices on 2026-12-02 found no prior proof of the full conjecture. Such searches cannot certify absolute historical priority.

Research directed by Jaime Nistal, with AI-assisted mathematical derivation and formalization through OpenAI Codex/Dot. No claim of original-author endorsement or independent human peer review.
