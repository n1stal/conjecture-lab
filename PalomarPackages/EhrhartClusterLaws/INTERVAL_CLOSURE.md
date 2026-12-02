# A finite-data closure characterization

**Supplement to the exact geometric solution of Question 5.3.**

Let \(\mathcal L_d\) be the set of normalized Ehrhart numerator coefficient
vectors of full-dimensional lattice polytopes in \(\mathbb R^d\). The main
theorem identifies every accumulation point with the mixed layer law of a
compact convex body assembled from finitely many integer layers, with at least
one genuinely continuous coordinate; it also constructs a realizing sequence.

We can eliminate the arbitrary convex-body fibres if we take the **closure** of
a countably parametrized family. For each finite
\(V\subset\mathbb Z^{d-1}\times\mathbb Z\), let \(Q=\operatorname{conv} V\)
have positive Euclidean volume. Define
\[
S_Q(t)=\sum_{a\in\mathbb Z^{d-1}}
\operatorname{length}\{y\in\mathbb R:(a,y)\in tQ\}.
\]
This is a finite sum, and each section is empty, a point, or a closed interval.
Define the vector
\[
u_j(Q)=\frac{\sum_{t=0}^{j}(-1)^{j-t}\binom{d+1}{j-t}S_Q(t)}
{d!\operatorname{vol}(Q)},\qquad 0\le j\le d.
\]
Let \(\mathcal I_d=\{u(Q):Q=\operatorname{conv} V\}\) range over these
finite vertex data. Then
\[
\boxed{\operatorname{Acc}(\mathcal L_d)=\overline{\mathcal I_d}.}
\]

This does **not** assert that every accumulation point is itself an element
of \(\mathcal I_d\). The closure is essential to the statement proved. One
should not interpret this as a finite system of linear inequalities or a
terminating exact membership algorithm. The original theorem remains the
exact one-body representation and gives a realizing sequence for every law;
the new theorem gives an additional countable, finite-data approximation
description, useful for concrete enumeration.

## Sufficiency

Group the integer vertices of \(Q\) by their first \(d-1\) coordinates.
The convex hull of the last coordinates in each group is an interval with
integer endpoints. Taking the convex hull of the union of these grouped
intervals gives exactly \(Q\). This is a special case of the geometric
model in the original theorem, with a single continuous coordinate.
Consequently every \(u(Q)\) is an accumulation point. The accumulation set
of any subset of a Euclidean space is closed, so it contains
\(\overline{\mathcal I_d}\).

## Necessity

Take any original model with \(r\) integer coordinates and \(k+1\)
continuous coordinates, so \(d=r+k+1\), and compact convex fibres \(C_b\)
on a finite set of bases \(b\). Denote its mixed body by \(K\), and
assume \(\operatorname{vol}(K)>0\). The main theorem constructs lattice
polytopes
\[
Q_q=\operatorname{conv}\{(b,\lfloor qx\rfloor):b\in Y,\;x\in C_b\},
\qquad q=1,2,\dots .
\]
The previously proved convergence gives, for each fixed \(t\),
\[
q^{-(k+1)}|tQ_q\cap\mathbb Z^d|\longrightarrow L_K(t),
\quad q^{-(k+1)}\operatorname{vol}(Q_q)\longrightarrow\operatorname{vol}(K).
\]
Here \(L_K(t)\) is the original model's mixed slice count. Thus the second
quantity is eventually positive.

Choose one of the \(k+1\) continuous coordinates to be the last coordinate.
Permute coordinates so the first \(r\) are the original discrete base,
the next \(k\) are the other expanded coordinates, and the last is the one
reserved for lengths. This preserves lattice counts and volume. Define
\(S_{Q_q}(t)\) in the new coordinates as above.

For every closed real interval \([a,b]\) with \(a\le b\), the number of
integers in it is \(\lfloor b\rfloor-\lceil a\rceil+1\), a nonnegative
integer (possibly zero). The floor/ceiling inequalities yield
\[
\bigl|\#(\mathbb Z\cap[a,b])-(b-a)\bigr|\le1 .
\]
This also holds for the empty interval. It therefore holds for every
vertical section of \(tQ_q\).

By finiteness of the original bases and compactness of all fibres, there
exist positive integers \(A,B\) such that every coordinate of every
original base is bounded in absolute value by \(A\), and every coordinate
of every fibre by \(B\). The first \(r\) coordinates of \(tQ_q\) are
then bounded by \(tA\) and the next \(k\) by \(tqB\) in absolute value.
The number of potentially nonempty integer-indexed slices is at most
\[
(2tA+1)^r(2tqB+1)^k.
\]
Summing the one-dimensional discrepancy and dividing by \(q^{k+1}\)
gives the explicit estimate
\[
q^{-(k+1)}\left|S_{Q_q}(t)-|tQ_q\cap\mathbb Z^d|\right|
\le\frac{(2tA+1)^r(2tB+1)^k}{q},
\]
using \(q\ge1\). The right hand side tends to zero. Hence
\(q^{-(k+1)}S_{Q_q}(t)\to L_K(t)\). Finite coefficient extraction is a
finite linear combination of these limits. Dividing by the converging
scaled volume gives \(u(Q_q)\to\operatorname{law}(K)\). Each eventually
positive-volume \(Q_q\) is a finite integer vertex polytope, so its
\(u(Q_q)\) is an element of \(\mathcal I_d\). This proves the other
inclusion.

Both arguments hold in every fixed dimension. The proof uses the classical
integer interval discrepancy and the intermediate-sum valuation (neither
is claimed as new); what is new in this extension is the complete
accumulation-set criterion using only one continuous direction and finite
vertex data, following from the all-dimensional necessity and construction
of the original theorem.

## Lean map

- `IntervalDiscrepancy`, `CompactInterval`, `IntervalSum`: actual interval
  lattice discrepancy, arbitrary compact convex one-dimensional slices,
  and exact finite sum bound.
- `Repack`, `GroupVertices`, `BaseBox`, `RawRoundedVertices`,
  `SplitCoordinates`, `SplitRounded`: integral coordinate permutation,
  unchanged volume/counts, exact grouped body, explicit rounded vertices,
  and bounded number of base slices.
- `ScaledInterval`, `IntervalLawLimit`: normalized discrepancy, mixed
  count convergence, scaled volume and coefficient ratio convergence.
- `IntervalClosure`: the all-dimensional equality of the closed
  accumulation set and closure of the finite-data laws.
- `IntervalDefinitions`, `IntervalAlignment`: the elementary
  canonical definitions directly on finite vertex sets; exact alignment
  with the internal construction. The selected second theorem
  `BraunQuestion.braun_question_5_3_interval_closure` proves the displayed
  equality. The original selected theorem is unchanged.
