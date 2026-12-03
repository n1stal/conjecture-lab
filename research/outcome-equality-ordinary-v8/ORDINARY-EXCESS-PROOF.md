# Ordinary Bell facetness at the sharp setting threshold

3 December 2026. New extension of the independently audited, fully strict
projected sharp-excess theorem. The exact finite certificate below proves
the ordinary facet statement mathematically, with only exact integer
arithmetic. Strict Lean reconstruction is a subsequent step; do not
represent this as already kernel-checked.

## Exact theorem

The signed matrix W from the sharp-excess theorem at k=12, with 15 Alice
settings and 76 Bob settings and common alphabet C={0,...,11}, is not only
a projected equality facet but a facet of the full ordinary local Bell
polytope. Its affine dimension is
    d=(1+15*11)(1+76*11)-1=138941,
and the maximizing face dimension is d-1. Its actual physical and
nonsignalling optima remain 12 and its local optimum 11.

The existing monitored-apex lift extends to every k>=12 (proof below),
giving the same optimum setting excess 3 for **ordinary** equality-only
facets too. All statements are for rectangular scenarios. No claim of
Gill's unrestricted lower gap or ordinary ternary facetness.

## 1. Normal isolation by disjoint label swaps

A general ordinary score on a deterministic word is
    F(a,b)=c+sum_x A_x(a_x)+sum_y B_y(b_y)+sum_xy M_xy(a_x,b_y).
Suppose it is constant on all tight words (loss exactly one). Every global
permutation of C preserves tightness, so any linear combination of
relabellings of F with coefficients summing to zero vanishes on tight words.

For four distinct labels i,j,l,m, write r(u)=1[u=i]-1[u=j],
s(u)=1[u=l]-1[u=m]. Let sigma swap i,j and tau swap l,m. The double
difference (1-sigma)(1-tau) of F has no constant or marginal terms.
For each cell its table is exactly
    r(u)s(v) D_xy + s(u)r(v) D'_xy,
where D=M(i,l)-M(j,l)-M(i,m)+M(j,m), and
D'=M(l,i)-M(m,i)-M(l,j)+M(m,j).
To verify the identity, if neither input, or both inputs, belong to a
single swap support, one of the swaps cancels; only the two cross-blocks
between the disjoint pairs survive, with their alternating signs.
The global pair-interchange permutation (i l)(j m) exchanges r,s.
Adding/subtracting the two transformed normal equations gives
    sum_xy (D_xy+D'_xy)[r(a_x)s(b_y)+s(a_x)r(b_y)] = 0
and
    sum_xy (D_xy-D'_xy)[r(a_x)s(b_y)-s(a_x)r(b_y)] = 0
on every tight word.

All choices of four distinct labels are global relabellings of
(0,1,2,3). Thus these are the two **fixed canonical** rank systems checked
in Section 3, evaluated on all tight words. Both have full rank, so D=D'=0
for every cell and every four-distinct choice of labels.

## 2. Offdiagonal additivity and the remaining label-dependent diagonal

A real table M whose four-distinct mixed differences vanish has
M(u,v)=R(u)+S(v) for u!=v. For a direct proof, fix reference label r.
Set R(r)=0; for u!=r choose q outside {u,r} and set
R(u)=M(u,q)-M(r,q). For any v outside {u,r}, the mixed rectangle with
rows u,r and columns v,q gives M(u,v)=M(r,v)+R(u) (the v=q case
is immediate). Set S(v)=M(r,v) for v!=r. To define S(r), pick u0!=r
and take M(u0,r)-R(u0). For another u!=r,u0, choose q outside
{u,u0,r}; the rectangle with rows u,u0 and columns r,q shows
M(u,r)-R(u)=M(u0,r)-R(u0). All needed spare labels exist.

Apply the lemma cellwise and absorb R/S into the marginal terms. The
remaining joint table is U_xy(u)1[u=v], with arbitrary U_xy on C.

One single global swap (i j) now gives, with h(u)=1[u=i]-1[u=j],
the zero score
    sum_x (A_x(i)-A_x(j))h(a_x)
  + sum_y (B_y(i)-B_y(j))h(b_y)
  + sum_xy (U_xy(i)-U_xy(j))1[a_x=b_y]h(a_x).
Every such swap is conjugate to (0 1), so the third fixed rank system
in Section 3 implies all these coefficients vanish. Thus every remaining
marginal and diagonal coefficient is independent of the reported label.
The original ordinary score is a constant plus a projected equality
score. The already strictly checked projected normal theorem for W says
this equality score is proportional to W.

Consequently every ordinary real score constant on the tight full
deterministic behaviors is a constant plus a multiple of W on all local
deterministic behaviors. This is exactly the ordinary facet normal
criterion; it is insensitive to redundant normalization/no-signalling
gauges. The augmented one-party indicators (one constant coordinate and
all but one outcome per setting) span their full vector spaces. Their
products span the ordinary coordinate space, and every normalized local
behavior has constant coordinate one. Thus d=(1+15*11)(1+76*11)-1.

## 3. Exact rank systems

Set h(c)=1[c=0]-1[c=1], s(c)=1[c=2]-1[c=3], and three integer functions
    g_s(u,v)=h(u)s(v)+s(u)h(v),
    g_a(u,v)=h(u)s(v)-s(u)h(v),
    g_h(u,v)=1[u=v]h(u).
For g_s,g_a the unknowns are one real c_xy per cell; assume their
score sum_xy c_xy g(a_x,b_y) is zero on all tight words. For g_h
include arbitrary marginal coefficients alpha_x h(a_x), beta_y h(b_y).

For each of 64 blocker settings z, the certificate supplies a square
matrix of order15 (or16 for g_h). Every row is the difference between
two actual tight words differing ONLY in Bob's output at z. Hence
the score difference is exactly the dot product of that row with the
15 unknown cell coefficients c_xz (and beta_z for g_h). The exact
modular ranks are full. Since each integer matrix has nonzero determinant
modulo3, it is invertible over R. Thus every blocker-column coefficient
(and blocker marginal coefficient) is zero.

The remaining joint columns are the 12 Bob anchors. The certificate
supplies square rank matrices of order15*12=180 for g_s,g_a, and
180+15+12=207 for g_h including remaining Alice and Bob margins.
Each row is an actual tight word, evaluated on these remaining features.
Full rank over F3 again implies invertible over R. This eliminates all
unknowns, proving precisely the three zero-normal assertions required.

The pinned canonical-3.json contains 2867 distinct explicitly encoded
tight base words, the one-coordinate blocker modifications, and anchor
rows. It is independently replayed by verify_canonical.py, which checks
each word's actual 870 active signed comparisons and all rank blocks
by exact row-swapping Gaussian elimination over F3. No randomized
numerical rank, approximate determinant, or SDP oracle is used. The
generator was exploratory; only the finite selected integer certificate
and independent replay are needed for the proof.

## 4. Lift to every k>=12

Use the same monitored-apex shape as the existing strict all-k ordinary
family: Alice monitors every anchor and every extra; Bob monitors every
blocker, but not Bob's anchor copies. A fresh anchor is appended with one
new label, positive diagonal, and negative edges to all old monitors.

The required three exact seed witness properties hold:
1. Removing both existing copies of any anchor i leaves an unused old
   label i. Put extras on it and blockers on permitted tags avoiding i.
   Removing extra p leaves all blockers able to use their pth tags.
   Removing blocker t allows extras to choose exactly t and all other
   blockers to avoid the chosen extra labels. Hence deletion of any
   underlying vertex admits a perfect word.
2. Deleting the unmonitored Bob copy B_i of an anchor leaves label i
   unused on other Bob anchors. Put extras on i and all blockers on
   permitted tags avoiding i. Alice anchor labels remain distinct; all
   remaining tests pass.
3. In one extra fresh output label, give anchors their own old labels,
   extras any own-palette tuple, and all blockers the new label. All old
   tests pass. The monitored Alice settings omit the fresh label, while
   the monitored Bob settings (blockers) omit every old label; choose
   distinct omitted labels.

The existing analytic ordinary-facet lift uses precisely these
properties and k>=4. Iterating it preserves full ordinary and projected
facetness, increases each setting count and the alphabet size by one,
increases both local and algebraic/quantum values by one, and preserves
the actual normalized ququart witness by grouping the new setting to a
deterministic fresh outcome. Thus for every k>=12 we obtain
(m_A,m_B)=(k+3,k+64), L=k-1<Q=NS=S=k, with the full ordinary dimension
(1+(k+3)(k-1))(1+(k+64)(k-1))-1 and face codimension one.
This is an infinite construction, not a fixed numeric-case hillclimb.
