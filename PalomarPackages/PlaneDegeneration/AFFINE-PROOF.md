# Affine rainbow-free extension: exact projection and grid proof

Given a finite projective plane with a deleted infinity line i, let c be a
three-coloring of its affine points with no rainbow affine line. For every
point d of i, consider all affine lines through d. Define A_d as the set of
colors belonging to every bichromatic palette among these lines; monochromatic
lines impose no constraint. (In Lean this is allowedColor.) We show one
color can be omitted simultaneously from all A_d choices.

## 1. Every A_d is nonempty

Otherwise the three complementary two-color palettes AB, AC, BC occur on
parallel lines l,m,n respectively. For z on n, perspective projection
through z is a bijection from affine l to affine m: the projective
intersection with m is not at infinity, because xz cannot have direction d,
and every visible line has the same number q of points. Write S,T for the
A-colored subsets of l,m. If z is B, every image of S is A, since the image
point on AC cannot be B. If z is C, the reverse projection sends T into S.
There are both B and C points on n, so |S|=|T|. Consequently for *every*
z on n the projection takes S exactly to T. Take x in S and y in m\T.
Their joining line cannot have direction d; it meets n at a visible z.
That perspective maps x to y, contradiction. Hence every A_d is nonempty.

Lean: AffineGeometry.affine_projection, AffineParallel.no_three_parallel_palettes,
AffineGrid.allowed_exists. The bijections are actual slice subtypes, proved
injective by uniqueness of joins/meets and surjective by equal cardinality.
No assumption of a Desarguesian plane.

## 2. No three distinct forced colors

Suppose three infinity points d,e,f force exactly A,B,C respectively.
They are distinct. Because A_d is exactly {A}, there are rows in direction
d having palettes AB and AC. Because A_e is exactly {B}, there are columns
in direction e having palettes AB and BC. An allowed A prohibits any row
from containing both B and C, and allowed B prohibits any column from
containing both A and C.

Let R be the set of rows containing C and S the set of columns containing C.
For any line t in direction f, the points on t whose row belongs to R form
a set R_t with |R_t|=|R|: each row meets t in exactly one visible point and
the row incidences are disjoint. Similarly |S_t|=|S|.

Every point in R_t\S_t is A. Its row contains C, hence not B; its column
does not contain C, so the point is not C. Symmetrically every point in
S_t\R_t is B. The allowed color C in direction f prohibits t containing
both A and B. Therefore either R_t⊆S_t or S_t⊆R_t.

Take the intersection x of an AC row and an AB column. It is in R and
outside S, since the AB column cannot contain C. Its f-line t has
x∈R_t\S_t, forcing S_t⊊R_t, hence |S|<|R|.
Take the intersection y of an AB row and a BC column. It is outside R and
in S; its f-line u forces R_u⊊S_u, hence |R|<|S|. Contradiction.

Lean: AffineGrid.cut_card gives the exact transversal cardinality identity;
AffineGrid.no_three_forced_colors uses strict finset inclusions. This
avoids invoking an unformalized Latin-square coordinatization or any
uniformity assumption about monochromatic rows.

## 3. Extension and restriction

Since not all three colors are forced anywhere, choose k which is never
forced. Each nonempty A_d has a member different from k (otherwise it
would be the singleton {k}). Give d such a color, preserving every affine
color. The infinity line omits k; every other projective line has exactly
one infinity point, whose color lies in every bichromatic affine palette
along its direction. Neither type of line is rainbow. Thus the extension
is rainbow-free.

If all three colors occur on affine points, all occur on the completion.
Apply the separately proved projective rainbow coloring classification:
one class is a singleton or one class is the complement of a line.
A singleton color cannot occur only at infinity, because all three colors
occur in the original affine coloring. A complement line cannot be the
infinity line, since that would make all affine points monochromatic.
Restricting either classification gives the same conclusion for affine
points. In fact the color argument works even for q=2; the matroid
degeneration theorem separately uses the source's line-size validity.

Final strict Lean interface:
  PlaneDeg.Plane.color_theorem (G) (inf) : G.ColorTheorem inf.
Files AffineGeometry, AffineParallel, AffineGrid, AffineColor,
AffineColorShape, all checked with -DwarningAsError=true and only
propext, Classical.choice, Quot.sound. No external coloring theorem
premise remains.
