# A direct straight-line embedding of every twin tree

The graph (T_{b,d}^{(2)}) is obtained by replacing each vertex of a
complete rooted (b)-ary tree of depth (d) by two independent twins,
and replacing every parent-child edge by all four edges between its
twin pairs. Here (bge1) and (dge0). Its two-coloring is simply
level parity.

The following construction proves planarity exactly, without appealing
to an embedding theorem or a numerical drawing.

## Framed drawings and child ports

We maintain a drawing in which the root twins are at
(A=(0,0)), (B=(1,0)), all other vertices lie strictly inside the
triangle with vertices (A,B,(1/2,1)), and distinct segments meet
only at a common endpoint. The root twins are not joined by an edge.
The depth-zero drawing is just the two roots.

For (j=0,ldots,b-1), put
[
 ell_j=(2j+1)/(2b+1),qquad h_j=(2j+2)/(2b+1),
 qquad delta=1/(2b+1).
]
The two child roots are at (C_j=(1/2,ell_j)) and
(D_j=(1/2,h_j)). Draw the four parent-to-child edges as straight
segments. Place a copy of the framed depth-(d) drawing for each
child using the injective affine map
[
 M_j(x,y)=(1/2+(delta/8)y, ell_j+delta x).
]
It sends the two roots to (C_j,D_j), respectively.

Define a wedge
[
 W_j={(X,Y): 1/2le X<1,quad
       2ell_j(1-X)le Yle2h_j(1-X)}.
]
The affine map sends the closed parent triangle into (W_j) and its
interior into the strict wedge (all three weak inequalities strict).
Indeed, (0le xle1), (0le yle1), (yle2(1-x)).
Writing (eta=delta/8), the lower wedge inequality is immediate
from nonnegativity:
[
 ell_j-2ell_jeta y le ell_j+delta x.
]
For the upper inequality use
[
 2h_jeta yle4h_jeta(1-x)ledelta(1-x)
]
since (0<h_j<1). Strictness follows for interior points. The map
also keeps (X<1), and every point of (W_j) lies strictly within
the parent triangle, since (0<ell_j<h_j<1) and (Xge1/2).

Distinct wedges are disjoint because (h_j<ell_{j+1}) and
(1-X>0). Each wedge is convex, as it is defined by linear
inequalities, so each transformed subtree edge stays in its wedge.

## Why no edges cross

Two spokes from the same parent lie on different rays unless they
are the same edge; different rays meet only at that parent.
A left-parent spoke stays in (Xle1/2), and a right-parent
spoke in (Xge1/2). An intersection between a left and a right
spoke therefore lies at (X=1/2), at their common child endpoint.

A spoke can meet a child wedge only if that wedge belongs to its
own child pair; this follows from the separating height intervals.
A left spoke then meets it only at (X=1/2), and a right spoke is
on one of the bounding rays. A subtree edge cannot have both
endpoints among its two roots, because those roots are nonadjacent.
It therefore has at least one endpoint strictly inside the wedge.
A segment with an interior endpoint can touch the wedge boundary
only at its other endpoint. Consequently, a spoke intersects a
subtree edge only at the common child root, if present.

Edges in distinct subtrees cannot meet because their wedges are
disjoint. Edges within one subtree remain noncrossing because the
affine map is injective. The same wedge argument excludes unrelated
vertices from spokes or subtree segments. All vertices are distinct:
parents lie outside the child wedges; different wedges are disjoint;
within each wedge, injectivity of the affine map and the previous
drawing suffices.

This completes the depth induction.

## Machine-checked source

- `PortGeometry.lean`: exact height gaps, affine map, closed and
  strict wedge geometry, convex segments and affine preimages.
- `SpokeGeometry.lean`: every spoke-spoke and spoke-wedge
  intersection, strict interpolation and boundary endpoint theorem.
- `FrameDrawing.lean`: framed drawing invariant and internal
  segment/vertex transport.
- `AttachDrawing.lean`: all oriented adjacency cases for attaching
  (b) copies of any framed graph.
- `FamilyRec.lean`: exact bijection between the source indexed tree
  at depth (d+1) and two roots plus (b) copies at depth (d),
  preserving adjacency.
- `FamilyPlanar.lean`: the induction and final
  `treeGraph_planar` on every (bge1,dge0), with actual
  straight real segments. Only standard Lean axioms.

The result supplies genuine planar embeddings, not a combinatorial
predicate merely named "planar".
