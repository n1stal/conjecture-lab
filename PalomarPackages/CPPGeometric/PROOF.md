# A counterexample family to the geometric Kahn–Saks antiblocking speculation

Jaime Nistal, with Codex/AI assistance. No human peer review or original-author endorsement is claimed.

## Statement and exact source

Chan, Pak and Panova, [*Effective poset inequalities*, v3, §9.4](https://arxiv.org/html/2205.02798v3#S9.SS4), equation (9.1), ask if the shifted normalization

\[
F_Q(t)=\frac{\operatorname{Ehr}(Q,t-1)}{t^d}
\]

decreases weakly. Here \(\operatorname{Ehr}(Q,m)\) is the number of integer lattice points of \(mQ\), and \(t\) is a positive integer. The source explains that this fails for general integral polytopes (Reeve tetrahedra), but proposes that (9.1) holds for all integer-vertex antiblocking polytopes. It additionally states a restricted monotonicity assertion for \(t\) and \(kt\) with integer \(k\).

**The proposed antiblocking assertion is false, even for a single natural polytope in every dimension \(d\geq4\)**. In fact the sequence is strictly increasing at every consecutive pair \(t,t+1\), \(t\geq2\). Hence the multiple-dilation assertion also fails in its stated generality.

## The geometric family

For each integer \(d\geq4\), define
\[
Q_d=\{x\in \mathbb R^d:0\leq x_i\leq1\ (1\leq i\leq d),
\ \ \sum_i x_i\leq d-1\}.
\]

This is the unit cube truncated at the all-ones corner, or the independence polytope of the uniform matroid \(U_{d-1,d}\).

It is coordinatewise downward closed: if \(x\in Q_d\) and \(0\leq y\leq x\) coordinatewise then \(y\in Q_d\). It contains the open cube \((0,1/2)^d\), since \(d/2\leq d-1\), and is full-dimensional.

To prove integrality without assuming a polytope theorem, let \(V_d\) consist of all binary vectors other than \((1,\dots,1)\). Then \(V_d\subset Q_d\) and convexity implies \(\operatorname{conv}(V_d)\subset Q_d\). For the opposite inclusion, induct on the number of fractional coordinates of \(x\in Q_d\):

* With zero fractional coordinates, \(x\in V_d\).
* With exactly one fractional coordinate \(x_i\in(0,1)\), the sum of the others is an integer at most \(d-2\). Thus setting \(x_i\) to either zero or one preserves membership of \(Q_d\), and \(x\) is the corresponding convex interpolation.
* With two fractional coordinates \(x_i,x_j\), choose
  \[
  e_+=\min(1-x_i,x_j),\quad e_-=\min(x_i,1-x_j).
  \]
  Both are positive. The vectors \(y=x+e_+(e_i-e_j)\) and
  \(z=x-e_-(e_i-e_j)\) remain in the box, preserve total coordinate sum,
  and each has fewer fractional coordinates. The identity
  \[
  x=\frac{e_-}{e_++e_-}y+\frac{e_+}{e_++e_-}z
  \]
  completes the induction.

Therefore \(Q_d=\operatorname{conv}(V_d)\) is an integral antiblocking polytope of dimension \(d\).

## Exact count of all dilations

For integer \(m\geq1\), integer points of \(mQ_d\) are exactly tuples in \(\{0,1,\ldots,m\}^d\) having sum at most \(m(d-1)\). The full integer cube contains \((m+1)^d\) tuples.

The excluded tuples correspond bijectively, by \(y_i=m-x_i\), to nonnegative integer tuples satisfying
\[
\sum_i y_i\leq m-1.
\]
The upper bound \(y_i\leq m\) is automatic. Introducing a slack variable gives nonnegative solutions to a sum of \(d+1\) variables equal to \(m-1\), counted by stars and bars. Consequently,
\[
\operatorname{Ehr}(Q_d,m)=(m+1)^d-\binom{m+d-1}{d}.
\]
Setting \(m=t-1\) for \(t\geq2\) gives
\[
F_{Q_d}(t)=1-a_{d,t},\qquad
a_{d,t}=\frac{\binom{t+d-2}{d}}{t^d}.
\]

## Strict reversal for every consecutive pair

For \(t\geq2\), the binomial term is positive and
\[
\frac{a_{d,t+1}}{a_{d,t}}
=\frac{t+d-1}{t-1}\left(\frac{t}{t+1}\right)^d.
\]
This is strictly less than one precisely when
\[
(t+1)^d(t-1)>t^d(t+d-1).
\]

At \(d=4\), the left-hand side minus the right-hand side is the polynomial
\[
2(t-2)^3+10(t-2)^2+13(t-2)+1>0.
\]
For the induction from \(d\) to \(d+1\), multiply the strict inequality at dimension \(d\) by \(t+1>0\), then observe
\[
(t+1)(t+d-1)-t(t+d)=d-1>0.
\]
The inequality follows for all \(d\geq4\). Thus \(a_{d,t+1}<a_{d,t}\) and \(F_{Q_d}(t+1)>F_{Q_d}(t)\) for every \(t\geq2\).

In particular, for all \(t,k\geq2\), chaining these inequalities yields \(F_{Q_d}(kt)>F_{Q_d}(t)\), the strict reverse of the integer-multiple claim in §9.4.

For the smallest dimension in the family:
\[
F_{Q_4}(2)=15/16,\qquad F_{Q_4}(3)=76/81,\qquad F_{Q_4}(4)=241/256.
\]

## What this does not establish

This does **not** refute the original order-polynomial Kahn–Saks Conjecture 4.12. In fact \(Q_d\) is not a chain polytope of a poset in these coordinates. It contains every vector having ones in two different coordinates and zero elsewhere. Therefore if it were a chain polytope, no pair of distinct coordinates could be comparable (a comparable pair would violate a chain inequality). The poset would be an antichain, whose chain polytope is the full unit cube, contradicting exclusion of the all-ones vector. The geometric extension is strictly broader than the poset claim.

## Formal verification and prior work

The formal geometry proves the precise real-coordinate hull equality, finite vertex set, interior, and downward closure. The literal lattice point model uses integer vectors in the real dilation, with explicit equivalences for cube points, excluded deficits, weak compositions, and the count. The arithmetic proof is symbolic in both \(d\) and \(t\), with no finite-search hypothesis.

All solution modules compile under Lean 4.36.0 with the pinned mathlib and warning-as-error. The selected theorems depend only on propext, Classical.choice, Quot.sound. The canonical Challenge imports only Mathlib and uses verbatim proof-independent model definitions. This is a pre-publication mechanical check, not human review.

The shaved cube is a classical polytope; neither its integrality nor stars-and-bars is claimed as a novel standalone result. The new claimed implication is its refutation of the specific antiblocking monotonicity speculation and associated statement in §9.4. Searches for the exact geometric Kahn–Saks terminology, antiblocking Ehrhart monotonicity counterexamples, the source's authors, and current related literature did not locate an earlier explicit answer. The paper's arXiv v3 and author-hosted version retain the speculation and multiple inequality. The novelty check is not a guarantee of priority.
