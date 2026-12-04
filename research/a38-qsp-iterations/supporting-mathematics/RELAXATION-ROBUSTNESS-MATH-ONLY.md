# Robustness of the degree-six maximal FPI obstruction under fixed scalar relaxation
4 December 2026. Mathematical companion, no separate filing and no new Lean endpoint.

Use the independently audited path and exact winding certificate in PROOF.md.
For a fixed relaxation parameter lambda>0, the literal doubled-phase update
is p' = p + lambda(c-F(p)). On the invariant p1+p3=0 it has the same
scalar equations except that every residual is multiplied by lambda.

For every 0<lambda<2 and every path parameter 0<=alpha<=alphaStar,
the maximal root is locally attractive. Its derivative is the same lower
triangular matrix as before with diagonal entries 1-lambda*d_i, where
each d_i is in (0,1]. Therefore all three absolute diagonal values are
strictly below one. A sufficiently small positive successive coordinate
rescaling makes the sup operator norm <1, and continuity gives the
same open attraction basins argument for each fixed lambda.

The step-554 top coordinate at the explicit alphaStar is strictly above
2*pi when lambda=1. Every finite iterate of the exact real map is continuous
jointly in alpha and lambda, so by the strict margin the same winding
event holds for all lambda in a sufficiently small open interval about 1.

Moreover, write x=u-2*pi>=0. Since |sin u|<=min(x,1) and |G3|<=|sin u|,
after any point above the barrier,
  u' >= 2*pi + x + lambda*b - lambda*min(x,1)
     >= 2*pi + lambda*b + min(0,1-lambda).
This is strictly above 2*pi whenever
  0<lambda<1/(1-b);
here the fixed rational endpoint b is in (0,1), so this interval contains 1.
Intersect all these conditions to get a nonempty open relaxation interval
containing 1. At its every lambda the endpoint orbit cannot converge to
the unshifted maximal root, whereas the alpha=0 orbit is identically zero.

For each such fixed lambda, if every alpha orbit got arbitrarily close to
the maximal lattice, it would enter a local contraction ball and converge
to one literal lift. Its disjoint relatively open attraction basins would
cover the connected path, contradicting the two endpoint basin labels.
Thus for every lambda in this open interval the same physical degree-six
maximal-lattice separation conclusion holds at some strictly admissible
target. The target parameter may depend on lambda, and no uniform bad
parameter or quantitative width of the interval is asserted.

This does not address arbitrarily small scalar relaxation, adaptive damping,
line search, alternative starts, or convergence to an arbitrary nonmaximal
representation. It is an immediate robustness extension of the main
mathematical obstruction, not a separate solve.
