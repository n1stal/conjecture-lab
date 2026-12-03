# Independent mathematical and literal-source audit — 2026-12-03 UTC

Scope: mathematical proof candidate `PROOF.md`, exact SHA-256
6814d3dec1a3fb94c6f72459fbeb453f1cce91bb6e4562a83a1b302783ffc6cc.
I read the full manuscript and independently rederived the algebra,
rather than relying on the asserted normal criterion or a numerical
quantum example. No heavy compute or Lean replay was duplicated.

**Verdict: PASS mathematically.** I found no gap in the listed assumptions,
full quantifiers, facet proof, physical Born-rule violation, or the passage
from each facet to a quantum behavior with every Bob setting essential.

## Source match and scope

Original primary source: Emmanuel Zambrini Cruzeiro and Nicolas Gisin,
arXiv:2611.37893v1, 27 November 2026,
https://arxiv.org/html/2611.37893v1#S2 and #S11.
The paragraph following Theorem 1 explicitly asks for every finite
X,A,B>=2 a quantum behavior on precisely K=A^X-X(A-1) Bob settings,
nonlocal on all K and local after any one is deleted. The discussion in
Section 11 repeats this. The source proved the upper Helly cutoff and
nonsignalling tightness, not quantum tightness. The proposed theorem
answers precisely the remaining universally quantified quantum
existence question. The resulting worst-case cutoff follows from
the prior upper bound. The new result is not the prior facet construction,
nor exact unflagged-qubit setting sharpness, nor Gill's other conjecture.
The primary source is new; this is not an independently exhaustive
priority search or human peer review.

## Physical double tie

Let s=(alpha,b),t=(alpha',b') be tight deterministic words, with bit
difference at y0 and both local slopes zero there. The maximally
entangled real qubit state in local rotation bases yields diagonal
joint entries (1-d)/2 and offdiagonal entries d/2, where
d=(r-q)^2/[(1+r^2)(1+q^2)]. Its marginals are uniform before
grouping, so all additive Alice-only terms and Bob-only coefficients
keep their averaged values. The joint correction is exactly
(d/2)(b'_y-b_y)(u_xy(alpha_x)-u_xy(alpha'_x)). This remains valid
when merging equal labels, because the correction is then zero.
Summing over x in column y0 gives zero by the double tie.
With q_y0=1, r_x0=t and others zero, recomputing the sole mixed
entry gives d(t,1)=1/2-t/(1+t^2); the row contributions at y≠y0 are
Dt^2/[2(1+t^2)]. Column cancellation gives the exact residual
F(q)=(Dt^2-Kt)/[2(1+t^2)]. Substitution t=K/(|D|+1)
is strictly negative because K≠0 and
D-|D|-1<0. Thus no approximation, complex-vector proxy, or
postselection is involved.

## Both prior maximal-facet constructions

The full normalized non-signalling behavior coordinates are the
constant, nonzero Alice marginals, bit-one Bob marginals, and joint
nonzero-Alice/one-Bob terms. They give the usual additive/b_y-additive
unique decomposition on deterministic words: all-zero word,
single-coordinate changes and mixed two-coordinate changes separately
recover every coefficient. Every deterministic word admits a tight
response by minimizing independently the Bob bits. At ties, changing
only that one bit forces its candidate normal slope to vanish. The
two conditions on slope multiples and additive min-functions then
indeed force all normals to be common multiples of F. Nonzero slopes
show every y cannot be omitted even after non-signalling identities.

X>=3: the cyclic predecessor lines are pairwise disjoint. If j is not
pred(i), pred(i) is fixed zero on L_j and one on L_i; pred(i)=pred(j)
is excluded by injectivity. Otherwise pred(j) is distinct from i,j
since X>=3 and reverses the roles. The partition therefore has
X+A^X-XA=K cells. The min-functions are -cell indicators, and their
sum is constant -1. On a cell's tie set each single fixed-coordinate
mismatch gives the same required additive change -H(c); varying a free
coordinate while a fixed mismatch is present forces no additive
variation there. This recovers precisely a multiple of the mismatch
slope. Constancy of a candidate additive sum on each full coordinate
line forces every coordinate additive term to be constant. Each cell
nonempty then forces identical coefficients. For a line's two
distinct fixed coordinates, its two single-mismatch words are ties
with a nonzero individual slope difference. Minimizing the remaining
Bob bits preserves tightness.

X=2: directly min(-r_i+c_j,0)=-r_i+r_ic_j, and min(r+c-1,0)
=-1+r+c-rc. Their sum -1-(A-2)r+c is -h. The pair tie set contains
(0,0), all reference-row/column entries outside (i,j), and (i,j);
this forces zero constant, vanishing other additive contributions
and u(i)=-v(j). The star tie set is precisely nonzero/zero and
zero/nonzero pairs, forcing its slope multiple. Four-point difference
of each pair min-function is its matching pair indicator; star's
difference -1, so every additive sum forces all scalars equal. Both
star ties (1,0),(0,1) exist even A=2 and meet the qubit lemma.
The setting count (A-1)^2+1=A^2-2(A-1) is exact.

## From facet violation to all-setting quantum necessity

A proper supporting functional on a deleted-setting local polytope
lifts to a valid full functional. If it vanishes on the uniform
positive average of every full tight word, nonnegativity forces
vanishing separately on every one. The normal criterion makes it
a scalar multiple of F. Since the lift ignores the deleted setting
whose slope in F is nonzero, only the zero scalar is possible:
contradiction. This establishes relative interior of each deleted
projection in its entire normalized nonsignalling affine space.

The homogeneous alternative is also rigorously valid and convenient
for formalization: any linear annihilator of projected tight words
lifts to an annihilator of the full tight words, so it is zero by
indispensability. Projected tight words therefore span the whole
homogeneous coordinate vector space. Expand the projected actual
quantum vector in those words with real coefficients summing to
one (constant coordinate); extend by zero to the finite full set.
For finitely many deletion indices and tight words, there is one
strictly positive epsilon<1 making all
(1-epsilon)/N+epsilon*gamma nonnegative. These reconstruct the
full deleted joint tables by the exact normalized non-signalling
coordinate formulas. The full mixture violates F strictly.
Every strict subset is contained in one deletion and inherits
its local model. This does not assume any quantum-body interior.

## Actual physical mixture and outcome lift

The normalized pure flagged state has mutually orthogonal flag
amplitudes sqrt((1-epsilon)/N) and the normalized qubit block
sqrt(epsilon)Phi2. Both parties' outcome effects are blockwise
orthogonal projections summing to I; unused Alice labels are zero.
Since all measurement operators preserve the decomposition,
the cross-block Born terms vanish and the probabilities are
exactly the stated mixture. The state and all measurements are
finite-dimensional tensor-product objects. Bob's arbitrary extra
outcome projections may all be zero. Any hypothetical local model
for the lifted full distribution would become a binary local model
under 0-versus-nonzero deterministic coarse-graining, impossible.
Deletion decompositions lift directly. The source imposes no
strictly positive outcome-support requirement.

No unresolved mathematical condition remains in this manuscript.
End-to-end Lean and exact original/source statement formalization
are separate verification steps.
