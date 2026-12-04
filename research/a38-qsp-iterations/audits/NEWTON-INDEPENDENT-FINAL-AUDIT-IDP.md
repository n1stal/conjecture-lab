# Independent final source and semantic audit: A38

Date: 2026-12-04 UTC. Reviewed by an independent Codex research worker; no new Lean invocation, no external filing.

**Result: PASS.** All 13 source modules in `lean/MODULES.txt` were inspected, including their actual definitions, proof joins and literal endpoint. The staged and independently fresh `.olean` objects match byte-for-byte for every module. The fresh transcript ends `FRESH PASS 13/13 modules`. The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`; source scan found no sorry/admit/native_decide/custom-axiom escape. This audit does not claim a new independent kernel launch; the isolated fresh replay was run by the designated serial checker.

## Frozen hashes
- Solution.lean: `21fb3a7e075f9c4b6abdda1a7e210058b4409daaf93f95235eeb631dfe2a8e58`
- Solution.olean (staged and fresh): `f469cda2ca113696be55b8fc19a73a987c27eed26f2b42d2511b30bfb68ae21d`
- Physical.lean: `fc8c2f3c4d8f3a7741016a7d7792a0d97c98fbd6e2be0a6ad97e0d208a74029a`
- FamilyCoefficients.lean: `46fb2459a06075a5e0908e50e41214b91f8b07fe7575b43252f95afdb5413260`
- SmallTrig.lean: `6d935cee7dd46487f8cfc2e4c5b7c0a8621c8dee62f20ef93e06838b261772ba`
- RudinShapiro.lean: `a692da12523bb105aff8ffc77cc592795b25fd8a513791bf55c339a2c4e78a1a`
- paper/paper.tex: `c1a473e5254c592e785cd908822c462328342eb698692e1d923acfe62f1894a0`

## Actual semantic linkage
1. `Physical` defines actual complex 2-by-2 signal matrices (W=e^{i\theta X}), (R_z\), and the even palindromic product (V R_z(2\phi_0)V^T), with the source's reduced phases indexed from center to edge. `response` is exactly the imaginary upper-left entry. The real coordinate recurrence is proven equal to that product; the sum-of-squares invariant proves its bound by 1 for all real phases, not merely the selected instance.
2. `PolyModel` proves the actual response is a polynomial in (\cos 2\theta) of degree at most (m). `ChebModel` defines `coeffMap` via the genuine Mathlib Chebyshev basis and proves synthesis equals the physical response. `targetPoly` uses (T_{2j}(x)). `Sampling` proves injectivity and constructs a genuine linear sampling inverse from distinct nodes and the polynomial degree bound, not an assumed oracle.
3. `Derivative` proves differentiability of the actual coefficient map, its true Fréchet derivative (DF(0)=2I), (F(0)=0), and unique first step (c/2). Its `NewtonStep` is the literal undamped linear equation (DF(\Phi)(\Psi-\Phi)=c-F(\Phi)). At any physical saturation, the linear evaluation functional has zero derivative by an actual differentiable maximum; it cannot equal a strictly negative residual. Thus the next linear system is inconsistent, stronger than merely singular.
4. `SmallTrig` proves all-angle finite dyadic sideband estimate 12 and weights summing exactly (R). `RudinShapiro` proves finite sign recurrence and shifted cosine norm bound. `FamilyCoefficients` supplies actual disjoint natural-index coefficient definition, positive sentinel, exact pure-cosine regrouping, all-angle norm estimate, and arbitrary-small parameter existence. No numerical coefficient fitting.
5. `PulseCore` pulls the signal factors to the left, yielding successive axes (Z,-Y,-Z,Y) at (\theta=\pi/4). `BlockPulse` proves exact upper and lower (Y) angles (\pm\pi/2) for each negative block; ordinary matrix multiplication reverses its negative central rotation to positive. `FamilyPulse` connects the exact coefficients to these matrix products and total central rotation (\pi/4), giving physical response 1. `TargetPoly` verifies evenness, exact finite degree (2m) (not just a declared degree), and the actual interval bound by the arccos identity.
6. `A38.newton_failure_arbitrarily_small` in `Solution` universally quantifies every positive real epsilon. It includes nonzero highest coefficient, even real target with exact degree, pointwise uniform bound below both epsilon and 1, derivative/first-step uniqueness, actual physical saturation, and no solution to the second Newton system. The target is nonzero, so exact zero-start residual is not identically zero.

## Source and scope
The exact model is Dong--Lin--Ni--Wang, [arXiv:2307.12468v1](https://arxiv.org/pdf/2307.12468v1), Eqs. (2.4)--(2.9), (3.1), Algorithm 3.1 and §3.1's explicit even full-phase list; published SISC DOI 10.1137/23M1598192. Lin's [ICM survey](https://arxiv.org/abs/2510.00443), §9 (DOI 10.1137/25M1806120), discusses the open theoretical guarantee, and [OQP A38](https://openquantumproblems.com/p/A38) separately lists Newton and FPI. This settles the exact undamped zero-start Newton guarantee negatively, including every positive degree-independent target-supnorm radius. It does **not** settle FPI, damping, globalization, line search, numerical tolerances, or claim minimal degree. The paper's mathematical argument and scope exactly match the source endpoint. Related known Rudin--Shapiro and coefficient-norm convergence credited; bounded prior search is not absolute proof of novelty.

