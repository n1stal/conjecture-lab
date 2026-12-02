# Second-logarithmic-derivative counterexamples for chromatic polynomials

## Exact source

Fengming Dong, Jun Ge, Helin Gong, Bo Ning, Zhangdong Ouyang and Eng Guan Tay,
*Proving a conjecture on chromatic polynomials by counting the number of acyclic orientations*,
Journal of Graph Theory 96 (2021), 343–360, DOI 10.1002/jgt.22617,
arXiv:1803.08658v3, Section 6, Conjectures 2 and 3. Conjecture 2 asserts that
all derivatives of order at least two of the logarithm of the signed
chromatic polynomial are negative on the negative real axis. Conjecture 3
also asks that they be strictly between the corresponding quantities for a
proper chordal spanning subgraph and the complete graph on the same vertex
set. We refute both statements already at order two, with a strict sign
reversal.

## The actual graph and polynomial

Take two terminals and three internally vertex-disjoint paths, each having
32 edges, joining the terminals. There are 95 vertices and 96 edges. This
is the simple connected theta graph Θ(32,32,32), in fact planar, bipartite,
and of maximum degree three. The Lean graph uses the actual vertex type
Bool ⊕ (Fin 3 × Fin 31). Adjacency is exactly a consecutive pair on one of
the three paths, in either order. Each path parameterization is injective.

Let A_s and B_s count proper colorings of an s-edge path with endpoint
colors fixed and equal, respectively fixed and distinct. These are real
polynomials determined by

    A_0 = 1, B_0 = 0,
    A_(s+1) = (X−1) B_s,
    B_(s+1) = A_s + (X−2) B_s.

Indeed, condition on the color just before the final endpoint. It must
differ from the final color; if the two endpoint colors coincide, all
X−1 possibilities are different from the first color. If the endpoints
differ, exactly one of the X−1 choices equals the first color, and the
remaining X−2 differ. This is exact at every integer X≥2.
Conditioning on the two terminal colors of the theta graph gives

    P(X) = X A_32(X)^3 + X(X−1) B_32(X)^3.

There are X pairs of equal terminal colors and X(X−1) ordered unequal
pairs, with independently chosen interiors. The same formula gives zero
at X=0 and X=1, as it must for a nonempty graph having an edge. Thus this
is the unique chromatic polynomial, not a proxy for it.

## Exact sign certificate

Take x=−1/12. For a polynomial f define its jet to be (f(x),f'(x),f''(x)).
For products the exact jet rule is

    (a,b,c) * (d,e,f) = (ad, bd+ae, cd+2be+af).

Addition is componentwise; the jet of X−c is (x−c,1,0). Apply these
rules to the preceding 32 steps and the displayed vector expression for
P. The exact rational computations establish

    P(x) < 0,      P(x)P''(x)−P'(x)^2 > 0.

These are checked within the Lean kernel, using rational arithmetic and
decide +kernel, not native_decide or external certificates. The generic
jet-to-polynomial lemma proves that the three values are exactly the
evaluations of P, P.derivative, and P.derivative.derivative. The casts
from rationals to reals are proved using a ring homomorphism.

For an independently reproducible all-integer certificate, put z=12X,
a_s(z)=12^s A_s(z/12), b_s(z)=12^s B_s(z/12). Then

    a_(s+1)=(z−12)b_s, b_(s+1)=12a_s+(z−24)b_s,
    T(z)=12 z a_32(z)^3+z(z−12)b_32(z)^3
        =12^98 P(z/12).

At z=−1 the integer jets T_0,T_1,T_2 and D=T_0 T_2−T_1²
are reproduced by the short script exact-check.py. In particular T_0
is strictly negative and D is strictly positive; the second derivative
with respect to X of log(−P(X)) at X=−1/12 is 144D/T_0², approximately
1.4326660448. No floating-point estimate is used to infer the sign.

Since P(x)<0 and there are 95 vertices, the signed polynomial is positive
at this point. For every real polynomial nonzero at x and every nonzero
constant c, the calculus identity

    (d²/dx²) log(c P(x)) =
        [P''(x)P(x)−P'(x)^2]/P(x)^2

follows by differentiating P'/P in a neighborhood where P does not
vanish (the source applies it where cP>0). Lean proves this with actual
Mathlib derivatives and iteratedDeriv, using continuity and the quotient
rule. The second derivative is strictly positive: Conjecture 2 is false.

## Conjecture 3

For the complete graph on 95 vertices the chromatic polynomial is
K(X)=X(X−1)...(X−94), from counting injective maps into the palette. At
every real x<0 the signed K(x) is positive and the logarithmic second
derivative equals −sum_{i=0}^{94}(x−i)^(−2)<0. The Lean proof derives this
directly by induction and the product rule for logarithmic curvature;
it also verifies K counts all proper colorings. The theta graph is
neither complete nor edgeless, so the edgeless graph on its vertex set
is a chordal proper spanning subgraph. The conjectured strict upper
comparison with the complete graph is reversed by the preceding
positive versus negative second derivatives. Thus Conjecture 3 is false
under its original hypotheses.

## Formal model and scope

The selected statements use actual SimpleGraph and Polynomial ℝ, actual
Connected, and a chromatic-polynomial predicate defined by exact
proper-color counts for *all* natural palette sizes. Ordinary polynomial
uniqueness follows because the natural inputs form an infinite subset
of ℝ. The expressions in both statements are literal Mathlib iteratedDeriv
of the source's signed real logarithm, at a negative real witness,
with positivity of each signed value explicitly included. Neither
statement assumes a graph-polynomial identity or an analytic sign
certificate externally. The two standard mathematical facts that the
theta graph is planar and has maximum degree 3 are visually immediate
from the construction but are not selected Lean clauses.

The source conjectures quantify over all graphs and all orders k≥2.
A strict second-order counterexample therefore resolves them in full.
The prior root theory and generalized theta formula are credited in
SOURCE_AUDIT.md. This is not a claim to discover the theta chromatic
polynomial formula or chromatic roots of negative real part.
