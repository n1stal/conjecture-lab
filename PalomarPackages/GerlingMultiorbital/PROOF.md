# The multiorbital bivariate chromatic polynomial does not determine the orbital polynomial

Source: Melanie Gerling, *The Multiorbital Bivariate Chromatic Polynomial:
A Subgroup-Lattice Refinement*, [arXiv:2609.01866v5](https://arxiv.org/abs/2609.01866v5),
p.25 (conclusion), two explicit open questions.

We give a negative answer to the converse implication. In fact the same
example also shows that the multiorbital polynomial is not a complete
invariant of graph actions.

## Witness

Both graphs have vertex set (0,1,ldots,7) and the faithful action of
(C_2={1,	au}), (	au=(0 1)). Their edge sets, listed as unordered
pairs, are

[
egin{aligned}
E_A={}&01,02,03,04,05,06,12,13,14,15,16,23,45,46,47,56,57,67,\
E_B={}&01,02,03,12,13,23,24,25,26,27,34,35,36,45,46,47,56,57.
end{aligned}
]

The transposition preserves both graphs (vertices 0 and 1 are twins).
These graphs are not isomorphic: graph B has a universal vertex (vertex 2),
whereas A has none.

Let (P_A,P_B) be the bivariate chromatic polynomials and (Q_A,Q_B)
those of the respective quotients by (	au). In the quotient, merge 0
and 1 to vertex 0 and relabel old vertices (2,ldots,7) as (1,ldots,6).
The source convention retains loops and suppresses duplicates. In particular,
the edge (01) becomes a loop at quotient vertex 0.

For this group the source definitions specialize to
[
F_Gamma(C_2;x,y)=rac{3P_Gamma+Q_Gamma}{2},qquad
OP_{Gamma,C_2}(x,y)=rac{P_Gamma+Q_Gamma}{2}.
]
Indeed the trivial subgroup contributes (P_Gamma), while the full group
contributes ((P_Gamma+Q_Gamma)/2).

## Exact polynomial identity

Write (z=x-y), the number of unrestricted colors, and use (y) mutually
distinct restricted colors. For a subset (S) of vertices using restricted
colors, their induced graph must be properly colored, and the remaining
vertices may independently receive any of the (z) colors. Thus
[
P_G(y+z,y)=sum_{Ssubseteq V, S 	ext{contains no looped vertex}}
 z^{|V|-|S|}chi_{G[S]}(y).
]

The given vertex orders have the property that all earlier neighbors of each
vertex form a clique, for both original and both quotient graphs (after
discarding looped vertices from (S)). Consequently, for
[
d_S(i)=|{jin S:j<i, ijin E(G)}|
]
we have
[
chi_{G[S]}(y)=prod_{iin S}(y-d_S(i)).
]
This is the sequential coloring product: earlier neighbors must have
different colors; the current vertex has exactly (y-d_S(i)) options.
The argument for sufficiently large integers (y) proves the polynomial
identity; the checked natural-valued recurrence uses truncated subtraction
and is valid for all (y) including zero.

Applying this formula to the four graphs gives the following exact
coefficient differences at the indicated power of (z). Here
(D=P_B-P_A), (R=Q_B-Q_A).

| power of (z) | coefficient of (D) | coefficient of (R) |
|---:|---|---|
| 0 | 0 | 0 |
| 1 | (2y(y-3)(y-2)^2(y-1)) | (-3D_1) |
| 2 | (8y(y-2)^2(y-1)) | (-3D_2) |
| 3 | (4y(y-1)(3y-5)) | (-3D_3) |
| 4 | (8y(y-1)) | (-3D_4) |
| 5 | (2y) | (-3D_5) |
| 6, 7, 8 | 0 | 0 |

The table is reproducible using the following direct algorithm (with exact
polynomials in the indeterminate (y)):

```python
from itertools import combinations
import sympy as sp
y = sp.Symbol("y")
def coefficients(edges, n):
    E = set(tuple(sorted(e)) for e in edges)
    out = [sp.Integer(0)] * (n+1)
    for mask in range(1 << n):
        S = [i for i in range(n) if mask >> i & 1]
        if any((i,i) in E for i in S):
            continue
        p = sp.prod(y-sum((j,i) in E for j in S if j<i) for i in S)
        out[n-len(S)] += p
    return [sp.expand(p) for p in out]
def quotient(edges):
    f = lambda i: max(i-1, 0)
    return sorted(set(tuple(sorted((f(i),f(j)))) for i,j in edges))
```

Hence (R=-3D), proving (3P_A+Q_A=3P_B+Q_B).
But (D
e0), for example its (z^5)-coefficient is (2y).
The difference of ordinary orbital polynomials is
[
OP_B-OP_A=	frac12(D+R)=-D
e0.
]
In particular, at (y=z=1) (equivalently (x=2,y=1)),
[
(P_A,Q_A)=(19,15),qquad (P_B,Q_B)=(21,9),
]
so the multiorbital evaluations are both (36), whereas the orbital
evaluations are (17) and (15).

## Formal verification

The selected theorem models a graph on `Fin 8` by its Boolean adjacency,
requires both symmetries and the irreflexive diagonal, verifies the
nonidentity involution's automorphism property, and proves the two graphs
nonisomorphic. Colorings are actual finite functions into
`Fin y ⊕ Fin z`, with the literal source edge constraint. The involution
fixed-point counts are actual finite cardinalities.

The generic counting proof formalizes the decomposition by the restricted-color
vertex set, then the sequential clique-neighbor extension argument using
explicit bijections and available-color cardinalities. An explicit bijection
between fixed colorings and the quotient's generalized proper colorings
checks that loops are handled exactly.

The proof defines the univariate coefficient polynomial in (y) for each
power of (z), establishes degree at most eight, and connects it to the actual
count formula for (yge8). The finite arithmetic coefficient checks at
(0le yle16, 0le ale8) are kernel-checked using ordinary Lean `decide`,
not native evaluation axioms. Nine distinct values (8,ldots,16) determine
each degree-at-most-eight coefficient polynomial. The already checked smaller
values handle all (y<8). Thus the formal endpoint is equality at every
natural (y,z), not only sampled values. The ordinary orbital inequality is
independently checked at (y=z=1).

As a consequence of the source polynomial property, equality of these
evaluations on the entire natural grid gives equality in (mathbb Q[x,y])
(the substitution (x=y+z) is invertible). No conjectural algebraic or
combinatorial assumptions are used.

Selected theorem: `Gerling.gerling_multiorbital_converse_false`, module
`Solution.lean`. Standard Lean axioms only.
