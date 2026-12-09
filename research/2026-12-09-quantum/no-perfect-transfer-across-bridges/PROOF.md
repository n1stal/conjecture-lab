# No perfect state transfer across a nonpendant bridge (full Problem 1)

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## 1. Exact question and prior results

Gabriel Coutinho, Chris Godsil, Emanuel Juliano, Christopher M. van Bommel, *Quantum walks do not like bridges*, Linear Algebra and its Applications (2022), DOI 10.1016/j.laa.2022.07.009; arXiv:2112.03374v1 (Dec 6, 2021), §6, Problem 1, printed preprint p.17 (PDF index 16), https://arxiv.org/pdf/2112.03374 . It asks for an example or impossibility of adjacency perfect state transfer between ANY vertex of Y₁ and ANY vertex of Y₂ when the connected simple graph Z is made by joining rooted connected graphs Y₁ and Y₂ via one edge (X=P₂ in Fig.1), and both Y₁,Y₂ contain at least two vertices. Both transfer vertices can be far from the bridge; the established Theorem 11 only concerns the bridge endpoints themselves. This is the literal whole Problem 1, not their separate Conjecture 1 on subdivided/decorated paths or Problems 2/3 on strong cospectrality.

Two established theorems used with explicit credit:
1. Same 2022 bridge paper, Theorem 11 (preprint p.11, PDF index 10): if adjacency PST occurs between the two endpoints of a bridge then the connected graph is exactly P₂. In the original Fig.1 model, both rooted sides must be single vertices.
2. Gabriel Coutinho, Emanuel Juliano, Thomás Jung Spier, *The spectrum of symmetric decorated paths*, arXiv:2305.09406 (May 2023), LAA publication 2025; Theorem 14 in original preprint, p.17 (PDF index16), https://arxiv.org/pdf/2305.09406 . For every finite simple unweighted graph and distinct vertices with adjacency PST, the minimum positive transfer time for those vertices is at most π/√2. The theorem rules out π by the parity obstruction and the arithmetic spectral characterization yields the bound. Coutinho–Guo 2024 survey §2.1 explicitly cites this theorem. This universal bound is on the EARLIEST time for a given pair, not every odd-multiple recurrence. It is critical to apply the argument below at earliest transfer time.

The 2023/24 paper *No perfect state transfer in trees with more than 3 vertices*, Coutinho–Juliano–Spier, JCTB 168 (2024), 68–85, DOI 10.1016/j.jctb.2024.04.004, arXiv:2305.10199, https://arxiv.org/html/2305.10199, Theorems 8–9, settles graphs when EACH transfer vertex is incident to a bridge separating the pair, and in particular all trees except P₂,P₃. It does not settle arbitrary transfer vertices deep in the two components of a single bridge. Its §6 first paragraph uses the phrase “separated by a bridge” but immediately clarifies ij itself is a bridge and identifies [9]'s earlier endpoint result; this should not be mistaken for an arbitrary-side theorem.

## 2. Main theorem (original full scope)

Let G be a finite connected simple unweighted graph, with adjacency A. Let ab be a bridge. Removing ab partitions the vertex set into connected sets L,R with a∈L, b∈R, |L|,|R|≥2. Then for every x∈L and y∈R and every t>0,

  |(exp(itA))_{y,x}| < 1.

In other words there is no adjacency PST across any nonpendant bridge. There is no assumption on cycles, automorphisms, equality or cospectrality of the sides, degrees, or distances of x,y from a,b.

Corollary (stronger general wording): if a finite connected simple graph has at least 4 vertices, no two vertices separated by any bridge admit adjacency PST. Indeed if one bridge component is a singleton, its vertex has degree 1, and any PST target has the same degree (apply A before and after the unitary); so both transfer vertices are leaves. The 2024 Theorem 8 cited above excludes this for order≥4 (each leaf's incident edge is a bridge separating the pair). The two-vertex and three-vertex exceptional paths genuinely admit PST.

The new proof is based on a dynamical rank-one bottleneck capacity inequality and the old upper bound on earliest PST time, rather than a case-by-case spectral interlacing of the entire graph.

## 3. Rank-one bottleneck inequality: rigorous trace argument

Work over finite dimensional complex Hilbert spaces H_L⊕H_R. Let H be Hermitian in block form

  H = [[H_L, E], [E*, H_R]],  E = c |a><b|,

where a∈H_L and b∈H_R are unit vectors, c∈C. Let Ψ₀ be any N×k isometry (orthonormal k-frame). Define Ψ(t)=exp(itH)Ψ₀ and split into blocks Ψ_L(t), Ψ_R(t). For all t, Ψ*Ψ=I, hence

  M(t)=Ψ_L(t)*Ψ_L(t),
  Ψ_R(t)*Ψ_R(t)=I_k−M(t),
  0≤M(t)≤I_k.

Let λ_i(t) be M(t)'s eigenvalues with multiplicities (no need to choose differentiable eigenvectors or label them continuously). Let

  Θ(t)=Tr[f(M(t))]=Σ_i arcsin sqrt(λ_i(t)),   f(s)=arcsin sqrt(s).

These are exactly the principal-angle sum from span(Ψ(t)) toward H_R, viewing an angle π/2 for each left-contained direction, 0 for each right-contained direction. We will prove

  |Θ(t)−Θ(s)| ≤ |c| |t−s|.                              (1)

No smoothness of f at endpoints is assumed. For ε>0 regularize

  f_ε(s)=arcsin sqrt((s+ε)/(1+2ε)),
  f_ε'(s)=1/[2 sqrt((s+ε)(1+ε−s))]  for 0≤s≤1.

For ε fixed, f_ε is C¹ on an open neighborhood of [0,1]. The trace calculus identity for a C¹ Hermitian matrix curve M is

  d/dt Tr f_ε(M(t)) = Tr[f_ε'(M(t)) M'(t)].

For completeness this needs no differentiability or simplicity of individual eigenvalues. For a polynomial p, differentiate each matrix power and cycle factors under the trace: d Tr p(M)/dt=Tr p'(M)M'. On [0,1], approximate f_ε' uniformly by real polynomials q_n (Weierstrass), and set p_n(s)=f_ε(0)+∫₀ˢq_n(u)du. Then p_n→f_ε and p_n'→f_ε' uniformly. Spectral calculus gives uniform operator-norm convergence of p_n(M(t)) and p_n'(M(t)) on each compact time interval; M' is continuous and bounded. Integrate the polynomial derivative formula and pass to the uniform limits to obtain the integrated trace formula; the resulting integrand is continuous, establishing the displayed derivative identity.

Since Ψ'=iHΨ, block differentiation yields

  M' = i Ψ_L* E Ψ_R − i Ψ_R* E* Ψ_L.

Fix a time t and choose any orthonormal eigenbasis v_i of M. Write λ_i for its eigenvalues, α_i=<a,Ψ_L v_i>, β_i=<b,Ψ_R v_i>. The diagonal entry
  v_i* M' v_i = i c conjugate(α_i) β_i − i conjugate(c) conjugate(β_i) α_i
is real and has absolute value at most 2|c| |α_i| |β_i|. Thus

 |d/dt Tr f_ε(M)| ≤ |c| Σ_i |α_i β_i| /
                             sqrt((λ_i+ε)(1+ε−λ_i)).

If λ_i=0 then Ψ_L v_i=0, so α_i=0; if λ_i=1 then Ψ_R v_i=0, so β_i=0. These boundary terms vanish exactly, regardless of ε. For 0<λ_i<1, denominator ≥sqrt(λ_i(1−λ_i)). The vectors

  u_i=Ψ_L v_i / sqrt(λ_i),       w_i=Ψ_R v_i / sqrt(1−λ_i)

indexed over 0<λ_i<1 are each orthonormal in their respective Hilbert spaces. Indeed <Ψ_L v_i,Ψ_L v_j>=<v_i,M v_j>=λ_j δ_ij, and analogously on the right using I−M. Bessel and Cauchy–Schwarz give

 Σ_{0<λ_i<1} |α_i|/sqrt(λ_i) * |β_i|/sqrt(1−λ_i)
   = Σ_i |<a,u_i>| |<b,w_i>|
   ≤ (Σ_i |<a,u_i>|²)^{1/2} (Σ_i |<b,w_i>|²)^{1/2}
   ≤ 1.

Therefore |d Tr f_ε(M(t))/dt|≤|c| at all times, including repeated and boundary eigenvalues. Integrate for t,s. Finally f_ε→f pointwise on [0,1] (in fact uniformly), and trace is a finite sum; pass to ε↓0 at the two fixed times to prove (1). This is rigorous even if M's eigenvalues enter or leave 0 and 1 or cross.

This bound is independent of k and the sizes/norms of H_L,H_R. It quantifies the aggregate angle capacity of a single coupling, not the usual one-state probability flux bound. For example, moving k orthonormal left-supported states entirely into the right half needs time at least kπ/(2|c|). Our application k=2 is essential.

## 4. Apply to an arbitrary transfer pair across the bridge

Suppose for contradiction PST from x∈L to y∈R occurs. Use the earliest positive transfer time T, so by established Theorem 14, 0<T≤π/√2. Because U(T)=exp(iTA) is unitary, the modulus-one entry implies U(T)e_x=γ e_y for |γ|=1 (the column has unit norm). U commutes with A, hence

  U(T) A e_x = γ A e_y.

A is ordinary simple unweighted adjacency: no loops, so <e_x,Ae_x>=0, and ||Ae_x||²=deg(x)>0 (connected graph). Also ||Ae_y||=||Ae_x|| by unitarity, so same degree. Use the actual orthonormal two-frame

  Ψ₀=(e_x, A e_x/sqrt(deg x)).

At time T the frame is exactly γ(e_y, A e_y/sqrt(deg x)). The common phase has no effect on M. Across the bridge cut, A's offdiagonal block is literally |e_a><e_b|, because the bridge is the only L−R edge and has weight1. Thus the rank-one inequality applies with c=1.

Case A: neither transfer vertex is a bridge endpoint, i.e. x≠a and y≠b. Then e_x and Ae_x are both supported in L, since x has no edge across the cut. Their evolved partners e_y,Ae_y are both supported in R, because y has no cross edge either. Thus M(0)=I₂ and M(T)=0. Equation (1) gives

  T ≥ Θ(0)−Θ(T) = π > π/√2,

contradiction.

Case B: exactly one transfer vertex is a bridge endpoint. Without loss x=a and y≠b: if instead x≠a and y=b, reverse the pair and exchange sides. Reversal is legitimate because A is real symmetric, U(T) is symmetric, and the absolute values of transposed entries match. In this case deg(a)=r≥2, because the left component L is connected and has at least two vertices, and a has additionally the bridge neighbor b. Also Ae_a has exactly one nonzero coordinate in R, at b, equal to1. Since A has zero diagonal, the left part of Ae_a remains orthogonal to e_a. Consequently the initial two-frame's matrix M(0) is exactly diag(1,(r−1)/r). At time T, y≠b hence both evolved vectors lie entirely in R, so M(T)=0. Equation (1) and monotonicity give

  T ≥ π/2 + arcsin sqrt((r−1)/r)
    ≥ π/2 + arcsin(1/sqrt 2)
    = 3π/4 > π/sqrt 2.

The strict final inequality follows from 3/4>1/√2 (squaring positive values gives 9/16>8/16). Contradiction.

Case C: x=a and y=b. This is exactly Theorem 11 of the original 2022 paper, ruling out endpoint PST except when both sides contain only one vertex. Here both have at least two, contradiction. No new claim about this already-solved subcase.

These three exhaust all x∈L,y∈R. Thus no PST at the earliest transfer time, and consequently no PST at any positive time. This fully answers the original Problem 1 negatively.

## 5. Novelty and boundary

Search date 2026-12-09. Exact original primary statement above verified. The 2024 trees theorem/more general endpoint-incident cut-edge result is explicitly distinguished. The 2025 symmetric decorated paths paper solves original related path-between-endpoints results, not arbitrary vertices of two bridge components. The 2026 X. Song *Perfect state transfer on unicyclic graphs*, arXiv:2610.41572, characterizes unicyclic graph transfers, not arbitrary graphs. Contemporary normalized-Laplacian, pair-state, signed/directed, discrete-time and time-dependent hybrid-control work uses different models. No exact prior general nonpendant-bridge PST theorem found from multiple current searches for Coutinho et al.'s Problem 1, cross-bridge arbitrary vertices, cut edge, quantum walk principal angles / speed limit, current papers, and public indexed Conjectures.io, Delphi/Palomar, Left to Solve, TrureTuring and LAIF. Registry access is incomplete; no exhaustive guarantee. The rank-one principal-angle capacity bound may be a standard matrix-geometry consequence (we prove it directly and do not claim novelty for the generic estimate by itself). The application to the original arbitrary-side bridge problem is the full prospective new endpoint.


## Self-contained completion of the endpoint case and universal time bound

A direct argument also removes dependence on the prior endpoint theorem. Suppose PST transfers a to b, the ends of the separating bridge. Symmetry and unitarity imply U(T)e_b = γ e_a whenever U(T)e_a = γ e_b. Indeed the symmetric (a,b) entry has modulus one, hence the b-column has no other nonzero entry. Commutation with adjacency gives U A e_a = γ A e_b and equal degrees r = deg(a) = deg(b) ≥ 2. The frame with columns e_a and (A e_a − e_b)/sqrt(r−1) is orthonormal and lies entirely in L. At T its columns are γ e_b and γ(A e_b − e_a)/sqrt(r−1), lying entirely in R. Thus the same angle sum decreases from π to 0, impossible for T ≤ π/sqrt(2). This is independent of the known endpoint-only theorem, which remains credited as prior art.

Here is also a short self-contained proof of the known universal bound on an available positive adjacency-PST time (Coutinho–Juliano–Spier Thm 14, credited). Let A be a finite simple graph's integer adjacency matrix, with distinct vertices x,y, and U(t)e_x = γ e_y, t>0. For each real supported eigenvalue θ, let E_θ be the real orthogonal projector. Then e^{itθ}E_θ e_x = γ E_θ e_y. As both vectors are real, they differ by a sign ±, and the support is identical at x,y. Both signs occur, because e_x and e_y are distinct. Fix θ₀; n_θ = t(θ−θ₀)/π are integers, with at least one odd, since phase ratios are the sign ratios. Let g be the positive gcd of the nonzero |n_θ|; g is odd. Put k_θ=n_θ/g, α=πg/t>0. The integers k_θ have gcd one, θ−θ₀=k_θα; parity is unchanged because g is odd. Consequently PST also occurs at T=t/g=π/α. Every θ is an algebraic integer, and Bézout expresses α as an integer combination of the gaps, so α is an algebraic integer.

The product of (X−θ) over the distinct supported eigenvalues is the monic minimal annihilator of the rational vector e_x under A: spectral decomposition gives the product is the unique smallest-degree monic annihilator over ℝ, and solving the associated rational linear equations gives its coefficients in ℚ. The coefficients are algebraic integers because the roots are, hence integers. In particular the support mean μ is rational and Σ(θ−μ)^2 is rational. Writing θ−μ=(k_θ−mean(k))α gives α² = Σ(θ−μ)^2 / Σ(k_θ−mean(k))² ∈ ℚ; denominator is positive. Since α² is algebraic integral and positive, it is a positive integer.

Exclude α²=1. Then α=1 and all θ have integer gaps, so rationality of μ gives θ₀ rational and hence integral; every supported θ is integral. The two sign groups lie in opposite integer parities, because k parity is exactly sign ratio. The nonzero integer vectors e_x+e_y and e_x−e_y have minimal annihilators equal to products over their respective sign-group eigenvalues. Both products are monic integral polynomials. Modulo two they are powers of X and X+1 in some order, hence coprime in F₂[X]. Yet the vectors reduce to the same nonzero vector v, and both reduced annihilators annihilate v under A mod 2. Bézout gives v=0, a contradiction. Thus α²≥2; the available transfer time T=π/α≤π/sqrt(2). This argument avoids requiring a spectral classification theorem as an unchecked dependency, and combines with the exact rank-one-frame bound to give an entirely self-contained proof (using standard real analysis, spectral theorem, integer algebra).
