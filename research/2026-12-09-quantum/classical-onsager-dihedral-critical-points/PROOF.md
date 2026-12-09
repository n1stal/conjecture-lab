# Non-axisymmetric dihedral critical points for the classical Onsager kernel, every order

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Both mathematical arguments independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## 1. Exact numbered conjecture and scope

Jianyuan Yin, Lei Zhang, Pingwen Zhang, “Solution landscape of the Onsager model identifies non-axisymmetric critical points,” Physica D 430 (2022), 133081, arXiv:2104.09766v3, https://arxiv.org/pdf/2104.09766v3 . Their precise model in §1, equation (2), is the entropy-plus-quadratic functional of a probability density ρ on the unit two-sphere:
\[
E_\mu(\rho)=\int_{S^2}\rho\log\rho\,dA+\frac\mu2\iint_{S^2\times S^2}\sqrt{1-(x\cdot y)^2}\,\rho(x)\rho(y)\,dA_xdA_y .
\]
Here ∫ρ dA=1, ρ≥0, and μ>0. The kernel is the *actual* classical rod interaction, not a substitute polynomial.

The precise displayed Conjecture 3.5 in §3.4, PDF p14 lines 958–966, asks for a non-axisymmetric critical point with D_{2nh} symmetry for some μ>0 (n a positive integer, the discussion treats square n=2, hexagon n=3 and all higher orders). Equation (28), PDF p13 lines 883–896, explicitly defines this symmetry by invariance under azimuth shift π/n, azimuth reflection and latitude reflection in spherical coordinates. It does not require the stabilizer to equal that finite group or exclude larger finite symmetry. We prove the literal numbered existence statement for **every n≥1**, with exact invariance in that definition and genuine lack of axial symmetry about any axis. In fact, for n≥2 a local analytic branch of such critical points issues from an explicitly specified higher isotropic bifurcation value.

The authors then give a more detailed qualitative conjectural mechanism: successive *secondary* bifurcations from the oblate branch as μ increases, leading to densities equally distributed near 2n directions on a great circle. Our proof uses *primary* bifurcations of the isotropic state at higher eigenvalues, and does not establish secondary-branch connectivity; the independent variational argument below establishes large-μ concentration. This distinction is mandatory. Nor does the result prove Conjecture 3.4 about local/global minimizers. The constructed critical points can be saddles, and in fact are not local minima near the indicated bifurcations.

Prior: the paper above numerically observes n=2,3 and several cubic and icosahedral critical points, with a mathematical proof of icosahedral existence (Theorem 3.1); it explicitly states the same constrained-minimization approach does not work for arbitrary prismatic dihedral symmetry because lower axisymmetric prolate competitors retain that symmetry. J. M. Ball, arXiv:2008.04009v3 (2020), §3.3, proved cubic critical point existence and conjectured nonaxisymmetric bifurcations at higher isotropic spectral levels; he explicitly suggested symmetry restrictions. M. A. C. Vollmer, “Critical points and bifurcations of the three-dimensional Onsager model for liquid crystals,” Arch. Ration. Mech. Anal. 226 (2017), 851–922, arXiv:1509.02469v1, Theorem 1 and first-bifurcation Lyapunov–Schmidt analysis, gives the exact spectral sequence and first l=2 uniaxial branches (and some global continuation facts); the first bifurcation proof does not establish arbitrary dihedral order. We credit these directly. Searches exact Conj3.5, symmetry definition and authors, dihedral critical/bifurcation branches, current theorem registries (Conjectures.io, TrureTuring, Hexagon, Palomar, AIMath, LTS) and later Onsager work did not locate a full all-orders proof of the numbered conjecture. Priority provisional. We use standard Gaunt/Wigner 3j identities and analytic Lyapunov–Schmidt machinery; the new point is to choose a suitable higher degree for each prismatic order, making a uniform two-mode nonaxisymmetric branch possible. No claim of new general bifurcation theory.

## 2. Statement

For every integer n≥2 put m=2n and choose
\[
l=\begin{cases}2n,&n\text{ odd};\\2n+2,&n\text{ even} .\end{cases}
\]
Then l is even, l/2 is odd, and m≤l<2m. In particular l≥6. At the isotropic bifurcation parameter μ_{l/2} given in (1) below there is a real-analytic branch of non-axisymmetric, positive smooth probability densities invariant under the prismatic D_{mh} group (the displayed symmetry equalities in the source). The branch exists on both sides of that bifurcation locally. The n=1 case of the stated invariance follows from any n=2 branch: the azimuth rotation by π is the square of rotation by π/2, while both reflections are retained, so D_{4h} invariance implies D_{2h} invariance. A non-axisymmetric density remains non-axisymmetric.

## 3. Actual Euler equation on the invariant Banach space

Write σ=dA/(4π), let f=4πρ be density with respect to σ, and f=1+u. Define
\[
(Ku)(x)=\int_{S^2}\sqrt{1-(x\cdot y)^2}\;u(y)\,d\sigma(y).
\]
Let P0v=v−∫v dσ. The Euler equation, on positive continuous f with integral 1, is precisely
\[
\mathcal F(u,\mu)=P_0\bigl(\log(1+u)+\mu K u\bigr)=0.
\]
Indeed additive constants from the entropy derivative and K1 disappear. This equation holds pointwise. It implies the unrestricted Euler–Lagrange stationarity for all bounded mean-zero perturbations of ρ, not just invariant ones. Equivalently, ρ is a critical point in Ball’s ordinary L-infinity Definition 2.1 / Proposition 2.1 and in the source's stationary equation. Positive continuous solutions are bounded away from zero on compact S² and smooth by Ball Theorem 2.2 (the square-root kernel is absolutely continuous with integrable derivative).

Let G=D_{mh} denote the subgroup of O(3) generated by rotation 2π/m about the z-axis, reflection in a fixed meridional plane (azimuth θ→−θ), and reflection z→−z (latitude φ→−φ). These are precisely the transformations in source (28). Work in the real Banach space X of continuous, G-invariant mean-zero functions with the supremum norm. For ∥u∥∞<1, the logarithm is analytic as a map in C(S²), by its uniformly convergent power series on strictly smaller balls; P0 and K are bounded linear. Thus F is real analytic jointly in u and μ, with values in X. The invariance follows from orthogonal symmetry of kernel and σ. K preserves mean-zero (Fubini and constancy of K1) and G-invariance; therefore P0K=K on X. K is compact on C(S²): the images of its bounded unit ball are bounded and equicontinuous by uniform continuity of the kernel on compact S²×S²; use Arzelà–Ascoli. Restriction to closed X is compact.

The linearization at u=0 is L_μ=I+μK, and the real spherical harmonics diagonalize K. The exact (normalized σ) eigenvalue on harmonics of even degree 2s≥2 is
\[
\kappa_{2s}=-\frac18\frac{\Gamma(s-\tfrac12)\Gamma(s+\tfrac12)}{\Gamma(s+1)\Gamma(s+2)},\qquad
\mu_s=-\frac1{\kappa_{2s}}=
8\frac{\Gamma(s+1)\Gamma(s+2)}{\Gamma(s-\tfrac12)\Gamma(s+\tfrac12)}. \tag{1}
\]
This is the exact Funk–Hecke coefficient (Vollmer's spectral theorem, quoted with multiplicity 4s+1 in Yin et al §3.4). To convert their surface-area kernel eigenvalue (−π/2 times the gamma ratio, omitting coupling μ) divide by 4π. Hence μ1=32/π, μ2=256/π, μ3=4096/(5π), agreeing with the primary. Every odd degree has eigenvalue zero, as kernel even. The constant eigenspace is absent from X. The negative coefficients are strictly distinct: gamma recurrence gives magnitude ratio between s+1 and s as (s−1/2)(s+1/2)/[(s+1)(s+2)]<1. Thus, at μ0=μ_{l/2}, the entire kernel of L_μ0 in X is its degree-l G-invariant harmonic space. There are no hidden eigenvectors on C(S²) since such functions are also in L²(σ), and the complete spherical harmonic basis gives these same eigenvalues by Funk–Hecke.

Because m≤l<2m, azimuth rotation by 2π/m selects only orders 0 and ±m among degree-l harmonics. Meridional reflection selects the real cosine combination at ±m. Horizontal reflection retains both (l and m even, so their associated Legendre functions have even parity in z). Hence this space has real dimension exactly 2. Use an orthonormal basis (for L²(σ))
\[
q=\sqrt{4\pi}\,Y_l^0,\qquad r=\sqrt{8\pi}\,\Re Y_l^m,
\]
where the usual complex harmonics are orthonormal for dA, with Y_l^0 taking positive value at the north pole. In particular r has actual nonzero azimuthal frequency m. Reflection invariance follows directly from Y_l^m=C P_l^m(z)e^{imθ}. Both q,r have zero mean because l>0. Let P be the bounded projection on X onto span(q,r) via L²(σ) coefficients; it commutes with K (self-adjointness with symmetric kernel), and Y=(I−P)X is a closed invariant complement. The map (I+μ0 K)|Y is a bounded isomorphism: it is identity plus compact on Y, has trivial kernel by the spectral calculation, and therefore surjective and with bounded inverse by the Fredholm alternative.

## 4. Cubic moment signs (exact all orders)

Put A=∫q³ dσ and B=∫q r² dσ. The other degree-three integrals ∫q²r and ∫r³ are zero by azimuthal Fourier frequency, since q has frequency 0 and r has cosine frequency m>0. The sign of A is strictly positive. By the standard Gaunt identity for three spherical harmonics (NIST DLMF 34.3.22, https://dlmf.nist.gov/34.3.E22), with our positive normalization of q, it is a positive factor times the square of
\[
U=\begin{pmatrix}l&l&l\\0&0&0\end{pmatrix}
=(-1)^{3l/2}\sqrt{\frac{(l!)^3}{(3l+1)!}}\frac{(3l/2)!}{((l/2)!)^3}\ne0,
\]
where l is even (DLMF 34.3.5). Thus A>0. For B, the azimuthal integral of r² retains exactly the |Y_l^m|² term; the others have frequencies ±2m. As m even, overline{Y_l^m}=Y_l^{-m} by standard conjugation. Gaunt now expresses B as a strictly positive factor times
\[
U V,\qquad V=\begin{pmatrix}l&l&l\\m&-m&0\end{pmatrix}.
\]
Cyclic permutation of columns has no extra sign. We show V>0 for both choices of l. From Racah's factorial formula (DLMF 34.2.4, https://dlmf.nist.gov/34.2.E4), V is a positive prefactor (phase exponent l−l−0=0) times the finite alternating sum
\[
\sum_{k=0}^{l-m}\frac{(-1)^k}{k!\,(l-k)!\,(l-m-k)!^2\,(m+k)!^2}.
\]
All listed factorials valid, since m≥4 and m≤l<2m; the range is exactly 0≤k≤l−m. If n odd then l=m, and this sum has one strictly positive term. If n even then m=l−2, l≥6, and there are three terms. Dividing by the initial strictly positive term, the expression is
\[
1-\frac{4l}{(l-1)^2}+\frac{2}{l(l-1)}>0.
\]
Indeed 4l/(l−1)²≤24/25 for all l≥6 (the real function is decreasing for l>1 by derivative, or compare l/(l−1)²=1/(l−1)+1/(l−1)²), and the final term positive. Thus V>0. Because l/2 is odd, U<0 by its exact sign. Consequently B<0. This sign proof covers arbitrarily large n without any enumeration or numerical spherical-harmonic calculation.

## 5. Two-mode Lyapunov–Schmidt reduction and genuine solutions

Use local parameter λ=1+μ κ_l, so λ=0 at μ=μ0 and μ=(λ−1)/κ_l. Write u=aq+br+w with w∈Y. The projected complementary equation
\[
(I-P)\mathcal F(aq+br+w,\mu(\lambda))=0
\]
has analytic solution w=W(a,b,λ) uniquely near (0,0,0), by Banach analytic implicit function theorem, using the isomorphism on Y from §3. For all sufficiently small λ, W(0,0,λ)=0 because the isotropic solution works for every μ. Furthermore W's derivatives in a,b at (0,0,λ) are zero: linearizing in those directions, (I-P)(I+μK)q=(I-P)(I+μK)r=0, and complementary derivative remains invertible by openness of bounded invertibility. Hence W=O((|a|+|b|)²) uniformly for λ in a small neighborhood; it has no a,b-constant or a,b-linear terms.

Remaining equations are coefficients against q,r of F. Since P(I+μK)w=0, use P0 log(1+u)=u−(1/2)P0u²+O(∥u∥³) to obtain exactly the analytic expansions
\[
\begin{aligned}
0&=F_1(a,b,\lambda)=\lambda a-\tfrac12(Aa^2+Bb^2)+R_1(a,b,\lambda),\\
0&=F_2(a,b,\lambda)=\lambda b-Bab+R_2(a,b,\lambda),
\end{aligned}
\]
where the R_i are analytic and have order at least 3 in (a,b), uniformly in λ nearby. Here the mixed moments vanish as shown in §4; mean subtraction contributes nothing against mean-zero q,r, and w changes quadratic terms only at order 3. Thus all coefficients of degree≤2 are precisely those displayed, not a formal approximation.

Set a=t, b=t s, λ=t ξ. For each small t define G_i=F_i(t,ts,tξ)/t², which extends jointly real-analytically to t=0 by the above exact power series. At t=0 these equations are
\[
G_1(0,s,\xi)=\xi-\tfrac12(A+Bs^2),\qquad
G_2(0,s,\xi)=s(\xi-B).
\]
Since B<0<A, the mixed root (ξ0,s0)=(B,√(2−A/B)) is real with s0>0. The Jacobian in variables (ξ,s) at this root is
\[
\begin{pmatrix}1&-Bs_0\\s_0&0\end{pmatrix},\qquad \det=B s_0^2\ne0.
\]
Ordinary real analytic implicit function theorem now gives exact analytic functions ξ(t),s(t) near 0, solving both G_i=0 with the indicated initial values. For each nonzero sufficiently small t,
\[
u_t=tq+t s(t)r+W(t,t s(t),tξ(t)),\qquad
\mu(t)=\frac{tξ(t)-1}{\kappa_l}
\]
gives F=0 pointwise (complementary part and both kernel parts vanish). Because μ0>0 and ∥u_t∥∞→0, μ(t)>0 and f_t=1+u_t>0 for sufficiently small t. Integral exactly 1 by X. The corresponding ρ_t=f_t/(4π) is an actual smooth probability density, solving the full Euler equation; it is not a solution only in a projected space. Indeed F(X,μ) ⊂ X and all components in X have been set to zero. It is automatically invariant under the three exact source symmetry equalities. Further, μ'(0)=B/κ_l>0, so the branch occurs at parameters on both sides of μ0 locally.

## 6. Genuine non-axisymmetry, all n, and limitations

For t≠0 small, the projection onto r is precisely b=t s(t)≠0 (W lies in Y). Therefore density is not axisymmetric about the z-axis, since the L² coefficient of any purely zonal function against frequency-m r vanishes.

Suppose instead it were axisymmetric about some other unoriented line e. This means invariance under the full SO(2) rotation subgroup about that line. Rotation R by 2π/m around z already lies in the stabilizer; conjugation forces invariance under rotations about Re as well. If these lines differ, their two infinitesimal generators and commutator span the full Lie algebra so(3). The closed subgroup they generate is then SO(3), and a continuous invariant density on the sphere is constant. To justify the subgroup statement, identify so(3) with R³ via angular-velocity vectors; nonparallel e,Re have cross product linearly independent of both. The Lie algebra of the closed stabilizer contains those three generators, hence is all of so(3), and SO(3) is connected. Constancy contradicts b≠0. Thus Re must be parallel to e. For m≥4 the rotation angle is neither 0 nor π, so its only invariant real line is its z-axis. This contradicts the already-proved lack of symmetry about z. Hence genuinely non-axisymmetric about every axis.

Handling n=1 by D_{4h} inclusion is faithful to primary equation (28), which specifies invariance, not full-stabilizer equality. For every n≥2 the constructed solutions also have nonzero Fourier order exactly m=2n, so their rotational symmetry around z cannot contain a larger cyclic rotation group: a function invariant under any additional z-rotation must leave its frequency-m component fixed. We do not require exclusions of additional non-coaxial finite symmetries (the definition does not require them).

These are critical points, not claimed minimizers. In fact l≥6 means μ0>μ1. The Hessian of the normalized functional at isotropic f=1 in any degree-2 harmonic direction has quadratic form coefficient 1+μ0 κ2<0. The second variation at a nearby positive f_t and μ(t) is ∫h²/f_t dσ+μ(t)∫hKh dσ, continuous in t for fixed harmonic h. Therefore this negative direction persists, proving the branch is not a local minimizer for small |t|. Positive directions of sufficiently high degree also exist, if desired. This underscores the distinction from Conjecture 3.4.

This proves the entire literal displayed existence Conjecture 3.5 of Yin–Zhang–Zhang for every prismatic order, including the actual classical Onsager interaction. The more specific secondary-bifurcation/oblate branch mechanism remains unproved; the independent supplement below establishes large-parameter concentration. This result is analytically independent of the smooth general-kernel counterexample to the minimizer-axisymmetry question in Ball (2020/2021).


## Large-parameter equatorial polygon concentration for the actual Onsager kernel

Supplement to the independent primary-bifurcation proof of Yin–Zhang–Zhang Conjecture 3.5, released December 9, 2026. This proves the entire displayed existence conjecture by a second variational argument and also its suggested limiting equatorial polygon distribution, for every order and every sufficiently large parameter. It does **not** prove that the resulting states lie on successive secondary bifurcation branches of the oblate solution, nor the classical minimizer-axisymmetry Conj3.4.

## 1. Exact setting and result

Source: Jianyuan Yin, Lei Zhang, Pingwen Zhang, “Solution landscape of the Onsager model identifies non-axisymmetric critical points,” Physica D 430 (2022), 133081, arXiv:2104.09766v3, https://arxiv.org/pdf/2104.09766v3 . See their equation (2), §3.4 equation (28) (D_{2nh} is **invariance** under azimuth rotation π/n and the two reflections), and the displayed Conjecture 3.5 on PDF page 14. They conjecture a nonaxisymmetric critical point of the actual classical functional for every prismatic order at some μ>0, followed by a stronger suggested mechanism of successive secondary bifurcations from the oblate state, producing density concentration at equally spaced points of a great circle. Ball 2020/21 Thm3.5 and prior 2022 Thm3.1 treat cubic/icosahedral invariant critical points by unconstrained symmetry-restricted minimization; the authors specifically note this strategy fails for the dihedral classes because axisymmetric prolate states share the same symmetry. Our extra symmetry-compatible local basin overcomes that obstacle. The primary-bifurcation proof is separate; see the first argument above for the source and prior-art screen. No native Lean verification or physical large-density extrapolation claim.

Let σ denote uniform probability on S². For probability laws μ on S² use interaction
\[
\mathcal E(\mu,\nu)=\iint_{S^2\times S^2}|x\times y|\,d\mu(x)d\nu(y),\quad
\mathcal E(\mu)=\mathcal E(\mu,\mu),\quad
J_\tau(\mu)=\tau H_\sigma(\mu)+\tfrac12\mathcal E(\mu),
\]
where Hσ is relative entropy and is +∞ for singular laws. Up to additive constant and positive scale, this is precisely the original free energy with coupling parameter μ_{paper}=1/τ: original entropy uses area dA, so Hσ shifts it by log(4π). The kernel |x×y| is exactly √(1−(x·y)²), not a substitute.

**Theorem.** For every integer n≥2 and every sufficiently small τ>0 there is a genuine positive smooth critical density of Jτ, invariant under D_{2nh}, non-axisymmetric about any axis. These critical densities can be chosen so that their probability laws converge weakly as τ→0+ to the uniform law on the vertices of a regular equatorial 2n-gon. Thus all sufficiently large original coupling parameters admit these solutions; for every fixed small disjoint cap around each vertex its mass tends to 1/(2n), and outside the caps mass tends to zero. The literal n=1 invariance case follows from n=2 (D_{4h} invariance includes D_{2h}), as required by the original definition. We do not make a concentration assertion on a 2-gon for n=1, which is intrinsically an axial limiting support and not the substantive polygonal case.

## 2. Polygon and potential gap

Fix n≥2, m=2n, and write c_j=(cos(2πj/m), sin(2πj/m),0) for j=0,…,m−1 (indices mod m). Let C={c_j}, ν=m^{-1}Σ_j δ_{c_j}, and e=E(ν). G=D_{mh} comprises rotations by multiples of 2π/m about z, their compositions with reflection θ→−θ, and the horizontal reflection z→−z. The group acts transitively on C. Its stabilizer at each c_j contains reflection in the meridian plane through c_j (θ→2θ_j−θ) and the horizontal reflection. Their common fixed vector space is the real line Rc_j. Also antipodal inversion belongs to G, since m even and inversion equals the half-turn about z composed with horizontal reflection.

Write V(x)=E(δ_x,ν)=m^{-1}Σ_j |x×c_j|. On the equator x=(cos θ,sin θ,0),
\[
V(x)=m^{-1}\sum_{j=0}^{m-1}|\sin(\theta-2\pi j/m)|.
\]
Between consecutive vertex angles, none of these sines is zero (the antipodes are also vertices). Therefore V is smooth on each such open interval with V''=−V<0; it is strictly concave there and continuous on its closure. Endpoint values are equal to e by transitivity and the identity e=m^{-1}Σ_j V(c_j). Thus V>e at all nonvertex equatorial points. For x off the equator but not at a pole, write its horizontal projection as √(1−z²)(cos θ,sin θ). Then |x·c_j|≤|cos(θ−θ_j)| for all j, with strict inequality whenever that cosine is nonzero. At least one is nonzero since n≥2 gives nonparallel directions. The function t↦√(1−t²) strictly decreases for t∈[0,1]; hence the off-equator V(x) strictly exceeds its projected equatorial value, so V(x)>e. At a pole V=1>e (ν has self terms zero and every term ≤1). We have proved
\[
V(x)\ge e\quad\text{with equality exactly when }x\in C. \tag{1}
\]
In particular, for every sufficiently small r>0, on the compact nonempty set {x: d(x,C)≥r}, where d(x,C)=min_j||x−c_j|| is chordal distance, the positive minimum gap
\[
g(r)=\min_{d(x,C)\ge r}(V(x)-e)>0 \tag{2}
\]
exists. Nonemptiness is clear for small r (e.g. poles). Note also the kernel is Lipschitz in either x or y with exact constant one for unit vectors: reverse triangle gives ||x×y|−|x'×y||≤||(x−x')×y||≤||x−x'||.

## 3. Near-cluster quantitative lower bound

Choose r∈(0,1/2] small enough that the open chordal caps U_j={x:||x−c_j||<r} are pairwise disjoint, and impose further bounds below. Consider any G-invariant probability law η supported in their union U (i.e. η(U)=1). The masses of U_j are all 1/m, by symmetry. Write η=m^{-1}Σ_j η_j with η_j the normalized restriction, so each η_j is invariant under the stabilizer reflections described above, and η_{j+n} is the antipodal image of η_j.

For random X∼η_j let q=||X−c_j|| and put d_η=E q and s_η=E q², independent of j by rotation symmetry. Clearly 0≤s_η≤r d_η. Since stabilizer invariance forces the mean vector to lie on Rc_j, the unit identity q²=2−2X·c_j gives
\[
\mathbb E X= a c_j,\qquad a=1-s_\eta/2. \tag{3}
\]
Here a∈[1−r²/2,1].

For independent X,Y∼η_j the chord distance d=||X−Y||≤2r and
\[
|X\times Y|=d\sqrt{1-d^2/4}\ge\sqrt{1-r^2}\,d.
\]
Conditional Jensen yields E_Y||X−Y||≥||X−a c_j||≥||X−(X·c_j)c_j||=q√(1−q²/4)≥q√(1−r²/4). Integrating proves
\[
\mathcal E(\eta_j)\ge\sqrt{(1-r^2)(1-r^2/4)}\,d_\eta\ge\tfrac12 d_\eta \tag{4}
\]
for r≤1/2. The same bound holds for E(η_j,η_{j+n}), since replacing Y by −Y preserves |X×Y| and η_{j+n} is exactly that antipodal law. Both corresponding center-pair interaction values are zero.

For all ordered center pairs (j,k) other than k=j or j+n, the center dot t0=c_j·c_k lies strictly between −1 and 1. Set Δ=1−max_{k not j,j+n}|t0|>0 (m≥4, finite nonempty such pairs). Choose r≤Δ/4. With independent X∼η_j,Y∼η_k,
\[
|X\cdot Y-t_0|\le||X-c_j||+||Y-c_k||\le2r\le\Delta/2.
\]
Thus all t=X·Y and t0 lie in [−1+Δ/2,1−Δ/2]. On this compact interval the function k(t)=√(1−t²) has k''(t)=−(1−t²)^{-3/2}, so |k''|≤M for some positive finite M depending only on n. Taylor's theorem gives k(t)≥k(t0)+k'(t0)(t−t0)−(M/2)(t−t0)². From (3) and independence, E t=a² t0. Its first-order contribution is k'(t0)(a²−1)t0≥0 since k'(t0)t0=−t0²/√(1−t0²)≤0 and a²≤1. The mean squared displacement is ≤2(E q_X²+E q_Y²)=4s_η. Consequently
\[
\mathcal E(\eta_j,\eta_k)\ge k(t_0)-2M s_\eta. \tag{5}
\]
Average over all m² ordered pairs. The m diagonal and m antipodal ordered pairs contribute at least (2m/m²)(d_η/2)=d_η/m above their zero center contributions. All other pairs contribute loss at most 2M s_η overall. Choose also r≤1/(4mM). Then
\[
\mathcal E(\eta)-e\ge d_\eta/m-2M s_\eta\ge\frac{d_\eta}{2m}. \tag{6}
\]
All choices of r are simultaneous positive choices depending only on n: first Δ and M, then cap separation and stated inequalities. No differentiability of η or lower moment regularity is assumed; this includes atoms and arbitrary near distributions.

## 4. Strict local minimum in a genuine weak-measure basin

We upgrade (6) to a weak neighborhood that admits arbitrary outlier mass, necessary for unconstrained Euler criticality later. For G-invariant probability χ, let d_χ=∫d(x,C)dχ. This is a continuous nonnegative functional in the weak topology, and zero exactly for G-invariant laws supported on C, i.e. exactly ν.

Fix the above r and g=g(r)>0. Choose ε>0 satisfying
\[
\epsilon\le r/4,\qquad \epsilon\le g/4,\qquad
\epsilon\le \frac{rg}{2(g+e)} .
\]
Since e≥0 and g>0 all bounds positive. Also take ε small enough to contain later cap approximants. Suppose χ G-invariant and dχ≤ε. Split into near η (normalized restriction to U={d<r}) and far ω (its complement), writing χ=(1−p)η+pω. Both restrictions inherit G-invariance. From dχ≥r p we have p≤ε/r≤1/4, so η well-defined. If p=0 use (6) directly. If p>0, ω well-defined too, and d_η in the previous notation equals its mean distance to C (the cap center is the unique nearest center when caps disjoint and r below half separation). Thus (1−p)d_η≤dχ≤ε and d_η≤(4/3)ε≤g/3<g/2.

Couple the near law η to the polygon law ν by replacing each near point with its cap center (equal cap masses). The Lipschitz bound in §2 shows
\[
\mathcal E(\eta,\omega)\ge\mathcal E(\nu,\omega)-d_\eta\ge e+g-d_\eta\ge e+g/2.
\]
No regularity of ω is needed: all its mass lies where d≥r, so potential gap is uniform by (2). Also E(ω)≥0. Expand the quadratic energy:
\[
\begin{aligned}
\mathcal E(\chi)-e
&=(1-p)^2(\mathcal E(\eta)-e)+2p(1-p)(\mathcal E(\eta,\omega)-e)+p^2(\mathcal E(\omega)-e)\\
&\ge (1-p)^2\frac{d_\eta}{2m}+p(1-p)g-p^2 e\\
&=(1-p)^2\frac{d_\eta}{2m}+p[g-p(g+e)]\\
&\ge(1-p)^2\frac{d_\eta}{2m}+\frac12 p g.
\end{aligned} \tag{7}
\]
Final bound uses p≤ε/r≤g/[2(g+e)]. Therefore E(χ)>e for every such χ≠ν: if p>0 it follows immediately; if p=0, d_η=0 only for χ=ν. We have established that ν is the UNIQUE global minimizer of interaction energy on the compact weak basin
\[
\mathcal B=\{\chi\in\mathcal P(S^2):\chi\text{ is }G\text{-invariant},\ \int d(x,C)\,d\chi(x)\le\epsilon\}. \tag{8}
\]
This is not a hard support constraint. The inequality budget is a continuous linear functional of the measure and allows arbitrary small far outlier mass. Invariance is weakly closed since G acts continuously, and hence B compact.

## 5. Positive-temperature interior minimizers and unrestricted Euler equation

For τ>0 minimize Jτ over B. Compactness and weak lower semicontinuity of relative entropy (via the standard variational formula), plus continuity of the bounded continuous interaction energy, give an attained minimum provided there is a finite-entropy law in B. For any small δ>0 with δ<min(ε,r), choose the uniform probability law η_δ on the union of the m disjoint radius-δ chord caps about C. This law is G-invariant, dηδ≤δ<ε, and its density is bounded (the total normalized cap area is mδ²/4>0), so entropy is finite. Moreover ηδ→ν weakly and E(ηδ)→e as δ→0. Thus every constrained minimizer χτ is a genuine absolutely continuous probability with finite relative entropy.

For any sequence τ_j→0+, let χ_j be any such minimizers. Since Hσ≥0 and E(χ_j)≥e on B, comparison to each fixed ηδ gives
\[
\frac e2\le\frac12\mathcal E(\chi_j)\le J_{\tau_j}(\chi_j)\le\tau_j H_\sigma(\eta_\delta)+\frac12\mathcal E(\eta_\delta).
\]
Take limsup in j and then δ→0 to deduce E(χ_j)→e. Every weak cluster is in B and has energy e, hence is ν by (7). This proves all constrained minimizers converge weakly to ν as τ→0, uniformly in the choice of minimizer in the sequential sense. In particular for every sufficiently small τ>0, every constrained minimizer satisfies dχτ<ε, by continuity and compactness (otherwise a sequence τ→0 with d=ε would contradict dν=0). The linear inequality constraint is then strictly inactive.

We now prove the actual unrestricted Euler–Lagrange equation rather than assuming differentiability at zero density or relying on formal symmetric criticality. Let χτ=fσ be such an interior minimizing law, and put V_f(x)=∫|x×y| f(y)dσ(y). It is bounded, continuous and G-invariant. Define
\[
b(x)=\frac{\exp(-V_f(x)/\tau)}{\int\exp(-V_f/\tau)\,d\sigma}.
\]
This is a strictly positive continuous G-invariant probability density, bounded away from zero by compactness. It need not itself lie in B. But for all sufficiently small s≥0 the mixture f_s=(1−s)f+s b belongs to B, because dχτ<ε and d(·,C) has bounded integrals; invariance and probability normalization remain. Its relative entropy finite and by convexity
Hσ(f_s)≤(1−s)Hσ(f)+s Hσ(b).
The interaction expansion is exact:
\[
J_\tau(f_s\sigma)-J_\tau(f\sigma)
\le s\left[\tau(H_\sigma(b)-H_\sigma(f))+\int V_f(b-f)d\sigma\right]+\frac{s^2}2\mathcal E((b-f)\sigma,(b-f)\sigma).
\]
Extend E bilinearly to finite signed laws; its last coefficient is bounded for probability-density differences because kernel bounded. By the explicit definition log b=−V_f/τ−log Z, the bracket is exactly −τD(f||b) where D(f||b)=∫ f log(f/b)dσ≥0, with equality iff f=b a.e. (standard strict relative entropy equality, or Jensen). This quantity finite since Hσ(f) finite and log b bounded. If f≠b, the linear negative term dominates the quadratic term for small enough s and contradicts minimality in B. Hence f=b a.e.

This proves the **full** exact stationary equation log f+V_f/τ=constant, positive continuous normalization, not merely variational stationarity within G or B. With area measure and ρ=f/(4π), this is precisely the original Euler equation at μ_{paper}=1/τ. For any admissible bounded zero-mean perturbation the first variation is zero, so the density is an unrestricted critical point. Ball 2020/21 Proposition 2.1 gives the same characterization; Theorem 2.2 gives smoothness for this absolutely continuous kernel on [−1,1]. We can choose the positive continuous (indeed smooth) representative of f. Invariance is preserved pointwise by this representative.

## 6. Non-axisymmetry and mass concentration

The limiting ν is not axisymmetric about any line: a continuous rotation subgroup preserving a finite support must fix each point individually (each point's orbit is continuous connected and lies in the finite set), which would force all vertices on its axis; m≥4 has nonparallel directions.

Suppose for arbitrarily small τ>0 one of the above constrained minimizers were axisymmetric about a line with unit vector eτ. Then choose a sequence τ_j→0 and axes e_j; by compactness pass to e_j→e. For each rotation angle θ, R_{e_j}(θ)→R_e(θ) uniformly as linear maps on S² (e.g. Rodrigues' formula). The axisymmetric invariant laws χ_j converge weakly to ν, so for any continuous test h,
∫h(R_e(θ)x)dν(x)=lim_j∫h(R_{e_j}(θ)x)dχ_j(x)=lim_j∫h(x)dχ_j(x)=∫h dν.
This holds for every θ, proving ν axial, contradiction. Thus for every sufficiently small τ all our basin-constrained minimizers are non-axisymmetric. Their smooth density solves the full stationary equation by §5. This proves the assertion for every n≥2 and all sufficiently large original μ_{paper}=1/τ. Since weak convergence is to uniform finite law and the boundary of each sufficiently small fixed vertex cap contains no vertex, its mass tends to 1/m; complement mass tends to zero. This is exact equal mass concentration on a great circle as expected in the source, without a numerical density ansatz.

The literal symmetry requirement is invariance (equation 28), so n=1 follows from n=2 as in the first proof. For n≥2, the weak-limit theorem in fact rules out continuous axisymmetry and extra azimuth rotation by any fixed angle not multiple of 2π/m in all sufficiently small-τ solutions; no maximal-stabilizer assertion is needed.

This variational proof establishes the complete numbered existence C3.5 and the described large-parameter equatorial concentration, as well as a new unbounded-parameter existence regime. It still does not prove that these states bifurcate from the oblate branch or any claimed connectedness/ordering of secondary branches. Do not present it as a proof of that more specific mechanism or the global minimizer-axisymmetry C3.4. It is independent of the local primary-bifurcation proof and supplies the expected concentrated configurations, not merely near-isotropic branches.

## Every higher isotropic bifurcation of the classical Onsager model admits non-axisymmetric critical points

Mathematical proof released December 9, 2026 after two independent adversarial audits. This answers a separate explicit conjecture of Ball 2020/2021 at every higher spectral level. It complements, does not replace, the two already independently audited proofs of Yin–Zhang–Zhang numbered Conjecture 3.5 and the general-kernel counterexample. Native Lean verification is pending.

## 1. Exact source and intended endpoint

J. M. Ball, “Axisymmetry of critical points for the Onsager functional,” arXiv:2008.04009v3, https://arxiv.org/pdf/2008.04009, §3.3 p13 lines1347–1362; published Phil. Trans. R. Soc. A 379 (2021), 20200110, DOI 10.1098/rsta.2020.0110. After citing Vollmer's exact isotropic bifurcation eigenvalues for the classical Onsager interaction, Ball explicitly conjectures that for every r>1 there is bifurcation to non-axisymmetric critical points, suggesting restriction to spaces invariant under appropriate O(3) subgroups. This is distinct from his following broad minimizer-axisymmetry question (which our separate polynomial-kernel theorem answers negatively). Yin–Zhang–Zhang's later Physica D 430 (2022), 133081, arXiv:2104.09766v3, §4 conclusion lines1140–1146 repeats the belief that larger isotropic bifurcation points lead to non-axisymmetric critical points; previous cubic/icosahedral existence at high parameter does not by itself prove a branch approaching the isotropic state at each exact spectral value.

M. A. C. Vollmer, Arch. Ration. Mech. Anal. 226 (2017), 851–922, arXiv:1509.02469v1, gives exact eigenvalues and the first l=2 isotropic bifurcation (uniaxial). Ball 2020/2021 Thm3.5 gives cubic-invariant critical points for parameters with instability in their symmetry class, not necessarily bifurcating at each higher eigenvalue. Searches quoted Ball higher-bifurcation statement, later Onsager branch work and current registries found no full all-level non-axisymmetric theorem. Priority provisional. We use standard compact spectral theory, polynomial harmonic decomposition and the established variational Morse-index bifurcation theorem, crediting the suggested symmetry-restriction strategy in the original. No claim of new abstract bifurcation machinery.

For the actual kernel k(x,y)=|x×y|=√(1−(x·y)²), normalized sphere measure σ, source's ratio μ of interaction coefficient to positive temperature, every higher even-degree spectral level l=2r, r≥2, is a bifurcation point from the uniform law of positive smooth nonconstant densities with full signed-coordinate-permutation symmetry. Every such nonconstant density is non-axisymmetric about every axis. Explicitly there are sequences of nontrivial solutions f_j→1 uniformly and μ_j→μ_r at each r≥2, where μ_r is the explicit isotropic crossing. This is the ordinary local mathematical definition of bifurcation; no claim of globally connected branches or Morse-index classification. The actual classical local/global minimizer conjecture remains open here.

## 2. The fixed symmetry group supplies every higher harmonic degree

Let G be the group of all signed permutations of 3 Cartesian coordinates (full cubic/octahedral reflection group of 48 orthogonal matrices). This is the same symmetry Ball uses in his Theorem3.5. It has no common invariant real line: a line invariant under every independent coordinate sign flip must be some coordinate axis (if a vector has at least two nonzero coordinates, flipping exactly one of them gives a nonparallel line), and coordinate permutations send each coordinate axis to another. Consequently any continuous nonconstant G-invariant function on S² is non-axisymmetric about every line. To see this, if invariant under all rotations about an axis e, conjugacy by any R∈G also implies invariance under all rotations about Re (even when R is orientation-reversing, conjugation sends the rotation subgroup to the corresponding rotation subgroup). If these lines differ, their infinitesimal generators and commutator span so(3), as identified with the cross product on R³; the closed stabilizer therefore contains all SO(3), forcing constancy. Thus a nonconstant function's axial line would have to be common G-invariant, impossible.

We now show that every even degree l≥4 has a nonzero real G-invariant spherical harmonic. Set
\[
P_4(x,y,z)=x^2y^2+x^2z^2+y^2z^2,\qquad P_6(x,y,z)=x^2y^2z^2.
\]
Every even l≥4 equals 4a+6b for nonnegative integers a,b: if l/2 is even use b=0, otherwise l/2 is odd≥3 and use b=1. The homogeneous G-invariant polynomial P=P_4^a P_6^b has degree l. It is not divisible over the real polynomial ring by R²=x²+y²+z²: at the complex point (1,1,i√2), R²=0, while P_4=−3,P_6=−2, so P≠0 there. (Real polynomial divisibility implies complex polynomial divisibility and vanishing at such a zero.) By the classical Fischer decomposition, the degree-l homogeneous polynomial has a unique representation P=H_l+R²Q_{l-2}, with H_l homogeneous harmonic of degree l and Q homogeneous of degree l−2. This basic decomposition applies over the reals; e.g. orthogonal harmonic decomposition follows from the polynomial Laplacian and positive Fischer inner product, where multiplication by R² is adjoint to the Laplacian. Since orthogonal transformations preserve harmonicity and R², uniqueness makes H_l G-invariant. If H_l=0 then R² divides P, contradiction. Its restriction to S² is nonzero (homogeneity), has integral zero for l>0, and is an actual G-invariant harmonic of degree l.

For clarity, the Fischer inner product proof uses homogeneous monomials x^α as an orthogonal basis with squared norm α!, a positive definite real inner product. Against degree-l and degree-(l−2) monomials, ∂²/∂x_i² is adjoint to multiplication by x_i², as verified from α_i(α_i−1)(α−2e_i)!=α!. Thus multiplication by R² has adjoint Δ, giving direct orthogonal decomposition of degree-l polynomial space as range(R²·)+ker Δ, hence the claimed uniqueness. No nonvanishing assertion about a formal harmonic projection is left unproved.

## 3. Actual Euler equation and all exact spectral crossings

Let f=1+u be probability density with respect to σ. Work in real Banach space X of continuous mean-zero G-invariant functions, supremum norm. Define K u(x)=∫|x×y|u(y)dσ(y) and P0 subtraction of σ mean. The actual positive-density Euler–Lagrange equation is
\[
F(u,\mu)=P_0[\log(1+u)+\mu K u]=0,\qquad \|u\|_\infty<1.
\]
This is analytic jointly in u,μ on its open domain, because the logarithm has uniformly convergent Banach-algebra power series on strictly smaller balls. K is compact on continuous functions by uniform equicontinuity of its image of bounded sets, continuous bounded kernel and compact sphere (Arzelà–Ascoli). It maps X to X, by rotational invariance and mean preservation, and is self-adjoint for L²(σ). It has the exact Funk–Hecke eigenvalue on degree 2s, s≥1,
\[
\kappa_{2s}=-\frac18\frac{\Gamma(s-\tfrac12)\Gamma(s+\tfrac12)}{\Gamma(s+1)\Gamma(s+2)}<0,\quad
\mu_s=-1/\kappa_{2s}.
\]
These values are Vollmer's spectral formula, as written in normalized form by Yin–Zhang–Zhang §3.4 (their area-measure K eigenvalues are divided by 4π). Odd harmonic eigenvalues are zero and constants excluded from X. Magnitude ratio between s+1 and s equals (s−1/2)(s+1/2)/[(s+1)(s+2)]<1, so all exact even nonzero levels distinct. For Ball's notation with interaction strength κ0>0 and temperature τ, the same ratio μ=κ0/τ corresponds to exact τ=κ0/μ_s; hence our result concerns each of his exact higher isotropic temperatures, not arbitrary parameter values.

Fix r≥2 and l=2r. Let E be the real degree-l G-invariant harmonic space, with any L²(σ)-orthonormal basis. By §2 its dimension d≥1. At μ0=μ_r, the kernel of F_u(0,μ0)=I+μ0 K on X is exactly E, by complete spherical harmonic spectrum and no other eigenvalue equality (continuous functions also in L²). The L²-orthogonal projection P onto finite E is bounded in supremum norm and commutes with K; Y=(I−P)X is a closed invariant complement. On Y, I+μ0 K is identity plus compact with trivial kernel, hence a bounded isomorphism by the Fredholm alternative. No assumption about d being odd or 1 is used.

As in the separate two-mode proof, choose scalar parameter λ=1+μκ_l and represent u=a+w, a∈E,w∈Y. Analytic implicit function theorem solves complementary equation (I−P)F(a+w,μ(λ))=0 uniquely for w=W(a,λ) near (0,0), where μ(λ)=(λ−1)/κ_l. Here W(0,λ)=0 for every small λ. Differentiating in a at a=0 gives D_a W(0,λ)=0, because (I−P)(I+μK)|E=0 and invertibility on Y persists near λ=0.

## 4. Variational reduced potential and bifurcation even at even multiplicity

Define on positive normalized densities near f=1, ignoring additive constants,
\[
\Phi_\mu(u)=\int(1+u)\log(1+u)\,d\sigma+\frac\mu2\int uKu\,d\sigma.
\]
Its directional derivative at any u for mean-zero h∈X equals ⟨F(u,μ),h⟩_{L²(σ)}, because entropy derivative's +1 vanishes against zero mean and the kernel is symmetric. The finite-dimensional real analytic function
\[
\psi(a,\lambda)=\Phi_{\mu(\lambda)}(a+W(a,\lambda))
\]
therefore has gradient in the Euclidean E (with the L² inner product)
\[
\nabla_a\psi(a,\lambda)=P F(a+W(a,\lambda),\mu(\lambda)).
\]
Indeed the chain-rule derivative against h+D_a W h has no second contribution: F lies in E by the complementary equation, while D_a W h∈Y is L² orthogonal to E. In particular equality ∇ψ=0 is exactly equivalent to the full Euler equation F=0 in this neighborhood. For each λ, a=0 is stationary and D²_a ψ(0,λ)=λ I_E, since D_a W(0,λ)=0 and L_μ|E acts as 1+μκ_l=λ.

We use the standard variational bifurcation theorem (Krasnoselskii / Smoller–Wasserman Morse-index form): for a continuous C² family of real potentials on a finite-dimensional Euclidean space with common stationary origin, invertible origin Hessians at the endpoints of a parameter interval and different Morse indices, there is a parameter in the interior from which nontrivial stationary points bifurcate from the origin. This theorem holds regardless of eigenvalue multiplicity parity. One precise primary literature statement is M. Izydorek, J. Janczewska, M. Starostka and N. Waterstraat, “The equivariant spectral flow and bifurcation for functionals with symmetries: part I,” Math. Ann. (2025), DOI 10.1007/s00208-025-03291-7, Theorem1.1, https://link.springer.com/article/10.1007/s00208-025-03291-7 . In the finite-dimensional case all Morse indices are finite, all Hessians Fredholm; the cited theorem is the standard non-equivariant form and requires exactly the differing indices with invertible endpoints. It is equivalently local critical-group continuation: if the trivial branch were uniformly isolated, continuation would give equal local critical groups, but nondegenerate maximum and minimum have their nonzero group in degrees d and 0 respectively. We need only the stated established theorem, not the more general equivariant results of that paper.

Apply to λ in [−δ,δ] for δ>0 small enough that ψ is defined on a uniform open ball of E. If a global domain is desired for the theorem, multiply ψ by a smooth cutoff in a that equals 1 near 0 and has compact support inside that ball, and extend by zero. This produces a C² family on all E, without changing its local stationary points or origin Hessians. At λ=−δ, Hessian −δI has Morse index d≥1; at +δ, +δI has index 0. Thus theorem gives bifurcation at some interior λ*. The only possible such parameter is λ*=0: for λ*≠0, D²ψ(0,λ*) invertible and ordinary implicit function theorem says the only nearby stationary branch is a=0, precluding bifurcation. Consequently there are actual nontrivial stationary points a_j≠0 tending to 0 with λ_j→0. They produce actual nonzero u_j=a_j+W(a_j,λ_j)→0 uniformly, and μ_j→μ0>0, solving F=0. This uses no approximate spectral truncation.

Because u→0 uniformly, f_j=1+u_j is positive for large j, mean exactly 1. It is G-invariant and nonconstant because P u_j=a_j≠0. The complete equation F(u_j,μ_j)=0 holds pointwise, not merely projected along E or Y in the full domain: F maps X to X and all its components have been set to zero. Thus these are unrestricted actual critical densities in the original model. The convolution kernel is absolutely continuous as scalar function on [−1,1], with integrable derivative, so the solutions are smooth by Ball's Theorem2.2. By §2 every nonconstant G-invariant density is non-axisymmetric about every axis line.

If one wants an actual local arc rather than only the standard bifurcating sequence, it also follows from the ordinary real-analytic curve selection lemma applied to the semianalytic finite-dimensional solution set { (a,λ): ∇ψ(a,λ)=0, ||a||²>0 } at its closure point (0,0), followed by analytic W. No graph in the parameter, global connectedness or ordering assertion is needed for Ball's stated bifurcation conjecture.

Since r≥2 was arbitrary, this proves **every higher isotropic bifurcation of the actual Onsager model has non-axisymmetric critical points**, as conjectured by Ball 2020/2021 and reiterated by Yin–Zhang–Zhang 2022. It includes all even harmonic levels, not only those used in the separate explicit prismatic two-mode construction. It does not assert these are full-space local minima; at r>1, the degree-2 direction is already negative at the isotropic state and remains negative for nearby positive critical densities. It does not assert connectedness to the oblate secondary branches or identify every non-axisymmetric state.

End.

## Prior-credit precision

Ball already explicitly constructs an invariant harmonic of every degree 2r≥4 in his own equations (3.14)–(3.15), arXiv p11. It is u(p)=P_{2r}(p_1)+P_{2r}(p_2)+P_{2r}(p_3), whose value at e1 is 1+2P_{2r}(0)>0 since |P_{2r}(0)|<1/2 for r>1. This is a complete alternative (and simpler) nonzero-harmonic input for §2. Credit Ball's original construction explicitly; the Fischer argument here is an independent elementary alternative, not a priority claim of existence of these harmonics. Ball only used his harmonics to show nontrivial cubic minimizers of the invariant class at lower temperatures, not bifurcation at every exact higher spectral crossing. The novel closure is the exact all-level gradient-bifurcation application in §§3–4, following his suggested symmetry subgroup approach.
