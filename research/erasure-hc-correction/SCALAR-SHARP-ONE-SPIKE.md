# One-spike variational formula for every finite uniform alphabet

Private mathematical checkpoint, 2026-12-03; not yet Lean-checked or priority-audited. This strengthens the exact integer-qudit criterion (C) in `QUDIT-WEIGHTED-TENSORIZATION.md`, permitting a one-dimensional scalar minimization independent of local dimension. It also gives the single-site classical threshold for every `1<p<q<∞`. It is not a claim of general quantum real-exponent tensorization.

Let d≥2 and `1<p<q<∞`. For a nonzero nonnegative vector x∈R^d define `M_r(x)=(sum x_i^r/d)^(1/r)`. The exact single-site retention threshold for uniform d-level erasure is the infimum

\[
 \mathfrak s_d(p,q)=\inf_{x\ge0,\,x\text{ not constant}}\frac{M_p(x)^q-M_1(x)^q}{M_q(x)^q-M_1(x)^q}.
\]

**Theorem.** This equals

\[
 \inf_{0\le u<1}
 \frac{\left(\frac{1+(d-1)u^p}{d}\right)^{q/p}-\left(\frac{1+(d-1)u}{d}\right)^q}{\frac{1+(d-1)u^q}{d}-\left(\frac{1+(d-1)u}{d}\right)^q}. \tag{E}
\]

In particular our exact uniform qudit quantum (2,q)-tensorization for every integer q≥2 reduces to this single real variable (and q=2 has threshold1). For d=2 the previously audited criterion is recovered. The uniform classical d-level channel has the same one-site criterion; standard classical product tensorization then extends it to every product, for all finite p,q.

### Moment extremizer lemma

Fix M>0 and C≥0 for which the compact nonnegative set `{x: ∑x_i=M, ∑x_i^p=C}` is nonempty. Among this set, every maximizer of `∑x_i^q` is, up to permutation, of the form `(b,a,...,a)` with `0≤a≤b`, including the constant and rank-one endpoints.

**Proof.** Let x be a maximizer. If exactly one coordinate is positive, the claim holds. If all d coordinates are equal, it holds. First suppose the positive coordinates contain at least two distinct values. On the positive face the gradients of the sum and pth moment constraints are independent: one is constant and the other is `p x_i^(p−1)`. Lagrange multipliers α,β give, on every strictly positive entry,

\[
 q x_i^{q-1}=\alpha+p\beta x_i^{p-1}.
\]

Set y=x^(p−1)>0. The function `q y^((q−1)/(p−1))` is strictly convex, so its intersection with an affine line has at most two points; thus the positive values are exactly two numbers 0<a<b. The slope pβ is the secant slope of this strictly convex function between a^(p−1) and b^(p−1), hence positive and strictly larger than `q a^(q−p)` (the slope from origin to the lower point). It follows α<0. At b, the derivative of the strictly convex function is strictly larger than pβ; multiplying by `(p−1)b^(p−2)` yields the positive diagonal second derivative of the Lagrangian:

\[
 q(q-1)b^{q-2}-p\beta(p-1)b^{p-2}>0.
\]

If there were two entries equal to b, the tangent direction +1,−1 on those two entries would have zero first derivative of both constraints. The constrained second-order necessary condition for a local maximum on the regular manifold inside the positive face requires the Lagrangian second derivative along that tangent to be nonpositive. The sum of the two positive entries above contradicts it. Thus b has multiplicity one.

There can be no zero coordinate in this two-positive-value case. If there were one, vary it to t>0, and adjust one a-coordinate and the b-coordinate so that the sum and pth moment remain constant. Their 2×2 constraint Jacobian is invertible, so the (one-sided) implicit function theorem supplies differentiable positive adjustments for sufficiently small t. Explicitly the equations are `a(t)+b(t)=a+b−t` and `a(t)^p+b(t)^p=a^p+b^p−t^p`; t^p is C¹ at 0 with derivative0 (extend as |t|^p if needed). The derivative of the q objective along the feasible curve at t=0 is `−α>0`, by the stationary equations and derivative of the two constraints. That contradicts maximality.

Finally suppose all positive entries equal c>0, with at least two positive entries and at least one zero. We show this cannot maximize. Vary a zero to t>0 and replace two c-coordinates by `m±v`, where m=c−t/2 and v≥0 solves

\[
 (m+v)^p+(m-v)^p=2c^p-t^p.
\]

For sufficiently small t there is a unique small v>0: at v=0 the left side is smaller than the right side by `p c^(p−1)t+o(t)>0`; the even function of v is strictly increasing for v>0; and at any fixed small v>0 the left side tends to a value strictly above `2c^p`. Therefore v→0. Taylor expansion about m, uniformly for m near c, gives

\[
 p(p-1)c^{p-2}v^2+o(v^2)=p c^{p-1}t+o(t),\qquad v^2=\frac{c}{p-1}t+o(t).
\]

The qth-moment change of the three modified entries is

\[
 (m+v)^q+(m-v)^q+t^q-2c^q
 =q c^{q-1}\left(\frac{q-1}{p-1}-1\right)t+o(t)>0.
\]

This preserves nonnegativity, sum and pth moment, again contradicting maximality. The only remaining cases are the all-equal vector or the rank-one endpoint, as claimed.

### Derive (E)

For any nonconstant x, fix both `∑x_i` and `∑x_i^p`; the ratio's numerator and its `M_1^q` term stay fixed, while maximizing `M_q^q` minimizes the ratio. The moment extremizer lemma supplies a vector `(b,a,...,a)` with b>a≥0 and the same constraints. It is nonconstant because strict Jensen made `M_p>M_1`; scale by b to set b=1 and u=a/b. Homogeneity gives the displayed one-dimensional criterion. Conversely each such vector is among the original admissible vectors. This proves equality.

### Correlation-bound consequence for d≥3

At the putative correlation boundary `s=(p−1)/(q−1)`, choose mean-zero h=(d−1,−1,...,−1), so E h²>0 and E h³=(d−1)(d−2)>0 for d≥3. For sufficiently small t>0 use positive eigenvalues `1+t h_i`. Expanding the raised one-site inequality, the left-minus-right constant, first and quadratic terms cancel. The cubic coefficient is

\[
 \frac{q(p-1)(q-p)}6\,\mathbb E h^3>0.
\]

Thus the correlation-bound condition is never sufficient at its claimed boundary for any d≥3 and 1<p<q<∞. This is a purely classical single-site obstruction. It is consistent with the binary quartic obstruction in `PROOF.md`, since d=2 has zero third moment.
