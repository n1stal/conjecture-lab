# Source convention and exact target

The target is Conjecture 5.1 of Saúl A. Blanco's *On the Laplacian spectral gap
of generalized pancake graphs*, arXiv:2608.15398v2, §5, p. 23 (September 3, 2026).
For every \(m,n\ge2\), it asks whether
\[
\psi_{m,n}=\beta_{m,n}
\quad\Longleftrightarrow\quad
(2\le m\le5)\ \text{or}\ (m=6,\ n\ge7).
\]
Here \(\psi\) is the gap of the full colored permutation Cayley graph and
\(\beta\) that of the induced color-position Schreier graph, both in the
unnormalized operator convention. The preceding Greaves–Zhu equality
conjecture was already disproved in Blanco's revision, with the
counterexample at \((6,2)\) explicitly credited to Qiyuan (Alex) Gu. This
package addresses the subsequent complete classification, not priority for
that counterexample.

## Actual state space and operators

Represent a deck by \((p,c)\), with \(p\) sending each label to its zero-based
position and \(c\) the label-indexed color vector in \(\mathbb Z/m\mathbb Z\).
For \(k\in\{0,\ldots,n-1\}\) the prefix reversal \(R_k\) maps position \(z\)
to \(k-z\) when \(z\le k\), and otherwise leaves it fixed. Acting with color
increment \(e\in\{1,-1\}\), the flip sends \(p\) to \(R_k\circ p\) and adds
\(e\) to exactly those colors whose old positions lie in the reversed prefix.
The inherited action on a distinguished label is the corresponding
position-color pair action.

For \(m=2\), the two color increments are equal. The source generating
colors are a Finset, so this coincident generator is counted only once.
For \(m\ge3\), they are distinct. Repeated transitions or loops in the
Schreier graph are handled by the generator sum, exactly as its operator
degree convention requires. The source Laplacian on either state space is
\[
(L f)(x)=\sum_{k}\sum_{e\in\{1,-1\}} (f(x)-f(\operatorname{flip}_{k,e}x)).
\]
The gap is the infimum of \(\operatorname{Re}\langle f,Lf\rangle/\|f\|^2\)
over nonzero complex functions of mean zero. For finite connected undirected
graphs this equals the least positive Laplacian eigenvalue, by the spectral
theorem. Both state spaces are exactly the colored permutation group and
the quotient recording the state of one distinguished label.

The standalone Challenge contains the elementary prefix/deck definitions
inline, importing only Mathlib. On the Solution side the same definitions
are in `PancakePrefix.lean`. Their proof fields use explicit public theorem
terms, so they elaborate identically in distinct modules. The generator sums,
energies, norms and Rayleigh sets are independently defined. It imports no
sibling source or spectral proof module. Its selected statement is exactly
`Pancake.blanco_conjecture_5_1`.

## Scaling and final case dispatch

The analytic proof uses the operator
\[
\mathcal L f=\sum_k\left(f-\frac{f\circ\operatorname{flip}_{k,1}
+f\circ\operatorname{flip}_{k,-1}}{2}\right).
\]
The source operator is \(L=\mathcal L\) when \(m=2\), and \(L=2\mathcal L\)
otherwise. The identical positive factor scales both Rayleigh quotients,
and the infimum scaling is kernel verified including nonemptiness and
boundedness of both Rayleigh sets. Thus equality and strict inequality
transfer exactly to the source convention.

The proof dispatches \(m=2,3,4,5\) via all-dimensional equality theorems,
\(m=6,n\ge7\) via an equality theorem, \(m=6,2\le n\le6\) via strict
inequality, and \(m\ge7,n\ge2\) via strict inequality. The final statement
has no case hypothesis beyond \(m,n\ge2\). The separate theorem
`Pancake.source_strict_outside_cases` also checks strict inequality outside the
equality regime.
