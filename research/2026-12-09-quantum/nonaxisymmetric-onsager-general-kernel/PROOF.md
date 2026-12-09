# Non-axisymmetric global minimizers for a smooth Onsager-type interaction: Ball’s general-kernel question

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## 1. Primary statement and related work

J. M. Ball, “Axisymmetry of critical points for the Onsager functional,” arXiv:2008.04009v3 (2020), final Phil. Trans. R. Soc. A 379 (2021), 20200110, DOI 10.1098/rsta.2020.0110. Primary PDF https://arxiv.org/pdf/2008.04009 . Its equation (1.1), §1 p1, is
\[
I_\tau(\rho)=\tau\int_{S^2}\rho\log\rho\,dA+\frac12\iint_{S^2\times S^2} k(x\cdot y)\rho(x)\rho(y)\,dA_xdA_y,
\qquad \int_{S^2}\rho\,dA=1,\quad\rho\ge0,\quad\tau>0.
\]
Here the only kernel assumption in §1 is continuity on [-1,1]; even kernels have head-to-tail symmetry. An axisymmetric density is a function of x·e for some unit e. Definition 2.2 defines the L-infinity local minimum, and Remark 2.1 establishes existence of a global minimizer. At the end of §3.3 (arXiv p13, printed journal proof p13), Ball explicitly leaves open whether local or global minimizers are axisymmetric for general kernels, highlighting the specific Onsager kernel as a particularly important case. The question is therefore negative already for one actual continuous kernel with a non-axisymmetric global minimizer. We establish the stronger condition that ALL global minimizers are non-axisymmetric on an explicit open temperature regime, with a nonnegative, even polynomial kernel.

Ball himself proves existence of non-axisymmetric critical points with cubic symmetry in Theorem 3.5 by symmetry-restricted minimization; critical points need not be local or global minima. Yin, Zhang and Zhang, “Solution landscape of the Onsager model identifies non-axisymmetric critical points,” Physica D 430 (2022), 133081, arXiv:2104.09766, finds numerous symmetry-broken critical points for the specific Onsager kernel, conjectures axisymmetry of its minimizers (Conj3.4), and discusses that latter unresolved problem. That conjecture for the particular kernel k(t)=κ√(1−t²) is NOT answered here. No claim of actual liquid-crystal materials or of the symmetry group of every positive-temperature minimizer beyond non-axisymmetry.

Cubatic orientational order has much earlier physical and computational literature: B. M. Mulder and colleagues, “Phase diagram of Onsager crosses,” Phys. Rev. E 58 (1998), 5873, https://doi.org/10.1103/PhysRevE.58.5873 (bifurcation and numerical phase analysis; orientations of crossed rigid rods); S. Romano, “Computer simulation study of a simple cubatic mesogenic lattice model,” Phys. Rev. E 74 (2006), 011704, https://doi.org/10.1103/PhysRevE.74.011704 (quartic interaction of full molecule frames, mean-field and Monte Carlo). These are related theoretical models and must be credited, but do not supply the following universal stable-minimizer exclusion in Ball’s single-axis S² density model. Exact-title, quoted-question, generalized/smooth scalar-kernel, quartic/cubatic, and registry searches (Conjectures.io, TrureTuring, Hexagon, Palomar, AIMath) did not locate a direct prior rigorous counterexample to Ball’s general question. Priority preliminary, not guaranteed. The pure zero-temperature ONB minimization belongs to standard frame-energy theory, so novelty is the strict finite-temperature global exclusion and exact axisymmetric energy gap, not the isolated frame-potential lower bound.

## 2. Main theorem

In Ball’s exact setting choose
\[
 k(t)=2t^2-t^4=1-(1-t^2)^2 .
\]
For every temperature parameter 0<τ≤1/1000, the free energy has a minimizer and no global minimizer is axisymmetric about any axis. In particular the general-kernel axisymmetry question has answer no, both for global minimizers and L-infinity local minimizers. Every minimizer is smooth, actually real-analytic, and antipodally even. We also prove that as τ tends to zero, every weak subsequential limit of minimizers is the equally weighted measure on three mutually orthogonal antipodal pairs, up to rotation.

Work with normalized surface measure σ=dA/(4π), probability μ=fσ=(f/(4π))dA. Let
\[
H_\sigma(\mu)=\int f\log f\,d\sigma\quad(\text{infinite if not absolutely continuous}),\qquad
E(\mu)=\iint k(x\cdot y)\,d\mu(x)d\mu(y),
\qquad J_\tau(\mu)=\tau H_\sigma(\mu)+\tfrac12 E(\mu).
\]
Then Jτ=Iτ+τ log(4π), the constant independent of μ; minimizers are identical. Relative entropy Hσ≥0 by Jensen. The compact probability space P(S²), with weak convergence, has lower-semicontinuous Hσ (e.g. the standard variational formula Hσ= sup_g{∫g dμ−log∫exp(g)dσ}, g continuous) and continuous E, since k(x·y) is continuous bounded. Thus Jτ attains a finite minimum (uniform density is a finite competitor), and each minimizer at τ>0 is a genuine density. This agrees with Ball Remark 2.1. For smoothness, apply Ball Proposition 2.1 (global minimizer is a critical point): f(x) is a positive normalization times exp(−(k*μ)(x)/τ). Our convolution is the restriction of a polynomial of degree≤4 in x, so this is real-analytic. For antipodal symmetry, since k is even, symmetrizing μ with its antipodal image changes no interaction energy; strict entropy convexity decreases J unless the density is already invariant a.e. Hence every minimizer is antipodally even.

## 3. Exact unconstrained and axisymmetric interaction minima

For any probability μ on S², M=∫xx^T dμ is real symmetric PSD with tr M=1. For unit x,y let t=x·y. From k(t)−t²=t²(1−t²)≥0,
\[
E(\mu)\ge \iint (x\cdot y)^2\,d\mu(x)d\mu(y)=\operatorname{tr}(M^2)\ge1/3.
\]
Equality is attained by ν, the probability with mass 1/6 at each of ±e1, ±e2, ±e3. Indeed pairwise dots are 0,±1, and M=I/3. In fact equality occurs precisely for distributions on three orthogonal lines, each carrying total mass 1/3 (arbitrary sign split). Both inequalities must be equalities. The nonnegative continuous function t²(1−t²) must then vanish on all support pairs, as follows from positivity of measure of support neighborhoods. Thus any two noncollinear support vectors are orthogonal; there are at most three support lines and M=I/3 forces exactly three lines of equal total mass. Conversely these distributions attain equality. Those that are antipodally even are exactly the uniform octahedral law.

The axisymmetric class has a strictly larger sharp interaction minimum, 5/13. To prove this, suppose any probability μ invariant under rotations about a line with unit vector e. Choose coordinates e=e3, z=x·e, let a=∫z² dμ and b=∫z⁴ dμ. Then 0≤a≤1 and a²≤b≤a (Jensen and unit bound). Averaging each x independently over azimuth rotations shows the second moment matrix is diag((1−a)/2,(1−a)/2,a), giving E of t² equal to a²+(1−a)²/2. For fourth moment, condition on x,y with axial coordinates z,w; independent uniform azimuth rotation gives relative angle φ uniform and 
\[
t=zw+\sqrt{(1-z^2)(1-w^2)}\cos\phi .
\]
This also holds at poles with horizontal radius zero. Odd cosine moments vanish, mean cos²=1/2, mean cos⁴=3/8. Thus
\[
\mathbb E t^4=b^2+3(a-b)^2+\tfrac38(1-2a+b)^2
\]
and consequently
\[
E(\mu)=F(a,b)=3a^2-2a+1-b^2-3(a-b)^2-\tfrac38(1-2a+b)^2.
\]
For fixed a, F is strictly concave quadratic in b; every b in [a²,a] has F(a,b)≥min(F(a,a²),F(a,a)). Algebra gives
\[
F(a,a)=a^2+\tfrac58(1-a)^2,
\quad F(a,a^2)-F(a,a)=\tfrac18a(1-a)(35a^2-25a+6)\ge0.
\]
The last quadratic has discriminant 625−840=−215<0 and positive leading coefficient. Therefore
\[
\displaystyle E(\mu)\ge a^2+\tfrac58(1-a)^2
=\tfrac{13}{8}(a-\tfrac5{13})^2+\tfrac5{13}\ge\tfrac5{13}.
\]
The sharp value is achieved among axisymmetric probabilities (not necessarily densities) by placing total mass 5/13 in the two poles and mass 8/13 uniformly around the equator. Necessity: equality requires a=5/13 and b=a (strict concavity and strict positivity of F(a,a²)−F(a,a) for interior a); since z²(1−z²) nonnegative, equality b=a forces support poles/equator. Rotation invariance then forces uniform equatorial mass, pole weights may split arbitrarily.

In particular, every axisymmetric density has Jτ≥5/26, regardless of τ, because relative entropy is nonnegative. This is a bound over all axes.

## 4. Explicit finite-temperature competitor and strict global inequality

Let δ=1/1000. Around the six coordinate unit vectors c∈{±ei} take open chordal caps Cc={x∈S²:||x−c||<δ}. The caps are disjoint since their centers are at mutual distances at least √2>2δ. Normalized area of a chordal cap is exactly δ²/4, as x·c>1−δ²/2. Let μδ assign mass 1/6 uniformly on each cap, i.e. density fδ=1/σ(U) on U=union of caps and zero outside. This actual density has finite relative entropy
\[
H_\sigma(\mu_\delta)=\log(1/\sigma(U))=\log(2/(3\delta^2))<20 .
\]
For last strict inequality, exp(20)>2^20=1,048,576>2,000,000/3. The derivative k'(t)=4t(1−t²) has absolute value ≤4 on [-1,1]. Couple x∼μδ to its cap center c∼ν and independently y to d, obtaining |x·y−c·d|≤||x−c|| ||y||+||c|| ||y−d||≤2δ. Hence |E(μδ)−E(ν)|≤8δ and E(μδ)≤1/3+8/1000. Thus for 0<τ≤1/1000,
\[
J_\tau(\mu_\delta)<\tfrac16+\tfrac{4}{1000}+\tfrac{20}{1000}
=\tfrac{143}{750}<\tfrac5{26}.
\]
The final exact margin is 5/26−143/750=8/4875>0. No axisymmetric density can minimize globally, while the minimizer exists and is regular as above. A global minimizer is also local in Ball’s exact L-infinity sense. This completes the full negative answer for admissible general kernels without numerical minimization or density ansatz restrictions.

## 5. Zero-temperature limit of every actual global minimizer

Let τ_j→0+ and choose a global minimizer μ_j. By compactness there is a weakly convergent subsequence. For each fixed δ sufficiently small, the preceding six-cap competitor (same construction) implies
\[
\tfrac12 E(\mu_j)\le J_{\tau_j}(\mu_j)\le \tau_j\log(2/(3\delta^2))+\tfrac16+4\delta,
\]
while E(μ_j)≥1/3. First take limsup in j for fixed δ, then δ→0, to obtain E(μ_j)→1/3. Any weak cluster μ has E(μ)=1/3 by continuity and is antipodally even by weak closure of antipodal symmetry. The equality classification of §3 then forces uniform measure on an orthogonal octahedron. This identifies all possible zero-temperature limits up to rotation; the rotation can vary with j. Conversely rotating a single cluster subsequence gives every such oriented octahedral law as a cluster of appropriately rotated minimizers, due to rotational invariance.

No conclusion about exact full cubic symmetry of the finite-temperature minimizers is needed or asserted; only the impossibility of an axial symmetry, with a strict exact energy gap at positive temperatures. No conclusion on the special attractive Onsager interaction κ√(1−t²) follows.

End.
