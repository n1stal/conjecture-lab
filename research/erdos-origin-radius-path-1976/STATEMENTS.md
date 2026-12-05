# Source and scope

[Erdős, *Extremal problems on polynomials*, Approximation Theory II (1976), pp.346–354](https://www.renyi.hu/~p_erdos/1976-12.pdf#page=4), printed p.349, last paragraph preceding §4, poses the origin path to radius 2^(1/n) in the closed unit lemniscate for zeros of modulus one. The endpoint must use the closed inequality because the value at zero has modulus one.

[Actual polynomial](source/OriginBase.lean): the monic degree-seven witness is the negative of p(z)=1−z^7+10^(−56)(z−z^6+12(z²−z^5)+64(z³−z^4)). Its native Mathlib polynomial coefficients and evaluation are complex numbers, not an interval or numerical abstraction.

[Exact root location](source/OriginRoots.lean): every complex root has modulus one. [Entire forbidden line](source/OriginLine.lean): |p(z)|>1 whenever Re z=10^(−10). [Exact forbidden target semicircle](source/OriginCircleComplex.lean): every |z|^7=2 with Re z≤10^(−10) has |p(z)|>1. The conjunction excludes every connected subset of the closed unit lemniscate from the origin to the target circle.

[Final actual conclusions](source/OriginFinal.lean): `erdos1976_origin_radius_counterexample` existentially gives a monic degree-seven polynomial with all roots unit, origin in its closed unit sublevel, and no connected subset containing the origin meeting the positive radius r with r^7=2; `erdos1976_origin_path_conjecture_false` negates the original universal path formulation with actual continuous complex-valued paths on the real interval [0,1]. [Axiom lists](FINAL-AXIOMS.txt).
