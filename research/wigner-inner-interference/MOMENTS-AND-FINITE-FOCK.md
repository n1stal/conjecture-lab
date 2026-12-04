# Additional exact consequences of the separated-packet counterexample

Private mathematical supplement. No Lean verification or priority claim. The
following statements are consequences of the actual continuous model in
PROOF-AND-SOURCE.md, not separate registry filings.

## Rank and sharp trace-norm obstruction

If a Hermitian trace-class operator A with integrable Weyl function F has trace
one and satisfies the inner identity, integrating it gives
(∫F)^2 = 2π∫F², so ∫F²=1/(2π). The usual Moyal/Plancherel identity gives
Tr A²=2π∫ F²=1 (for our finite-rank Schwartz operators this also follows
directly from the rank-one kernel products). If rank A≤2, its nonzero
eigenvalues λ_1,λ_2 would satisfy λ_1+λ_2=1 and λ_1²+λ_2²=1, hence
λ_1 λ_2=0; necessarily rank one and positive. The rank-three
counterexample is therefore of minimal possible operator rank.

For rank n, Cauchy–Schwarz bounds ||A||_1≤√n from Tr A²=1. The symplectic
Hadamard sign examples with n=4^r attain equality exactly, since every
eigenvalue is ±1/√n. They maximize trace norm at each such rank, not merely
diverge along a sequence. The total negative mass is (√n−1)/2.

## Characteristic strips and all polynomial moments

Let F0 be the Weyl function of the diagonal mixture n^{-1} Σ_i |f_i><f_i|.
In the original negative-momentum convention, define the ordinary
characteristic transform

    χ_F(u,v) = ∫_{R²} exp(-i(ux+vp)) F(x,p) dx dp.
 
For each cross Wigner term, actual one-dimensional Fourier inversion gives

    ∫_R exp(-ivp) W_ij(x,p) dp = f_i(x-v/2) f_j(x+v/2).

If i≠j and |v| is smaller than the distance between the two supports, the
right side vanishes for every x. For q_i=0,10,30 and unit-radius packet
support, this holds for all |v|<8. In the n-packet construction, the minimum
separation between supports is at least 8, and can be made arbitrarily large
by replacing every center q_i with L q_i, L≥1. All diagonal sign
coefficients equal one, so the real nonphysical F, the pure ψ and the
physical diagonal mixture have **identical characteristic transforms on a
whole strip**, not just at the origin. Everything here is Schwartz, so
differentiation under the integral is justified at every order.

In particular every polynomial phase-space moment ∫x^a p^b F agrees exactly
with both physical reference functions. Polynomial quantum observables in the
canonical X,P coordinates have polynomial Weyl symbols: this follows, for
example, by symmetrization and [X,P]=i, with all matrix elements finite on
the chosen compact smooth test functions. Thus every polynomial quadratic
positivity check Tr(A P(X,P)^* P(X,P)) agrees with the positive reference
state, even though A has a negative eigenvalue. There is no contradiction
with positivity criteria imposing determinacy/analyticity or requiring all
bounded observables rather than just polynomials.

Likewise any bounded-size set of displacement differences in a characteristic
positive-type (quantum Bochner/KLM) test can be hidden inside the common strip
by increasing packet separation. The characteristic matrix of such a test
is then exactly the physical one, including its Weyl phases. This does not
assert that a fixed F passes all possible global characteristic tests;
positivity must fail for some unbounded-scale test.

## Exact rigidity on finite Fock spans

This converse, previously derived by the APPT research worker and now audited,
explains why purely finite Fock truncation searches would miss the negative
answer. Suppose A is Hermitian of trace one, supported on a fixed finite
number of oscillator/Fock basis vectors. Its Weyl function F is Schwartz.
Then the inner identity forces rank A=1, even without assuming A≥0.

Let B be the 50:50 beam-splitter unitary corresponding to

    (z_1,z_2) ↦ ((z_1+z_2)/√2,(z_1−z_2)/√2),

and Q=B(A⊗A)B*. Exchange of the two original modes becomes parity Π on
the second (relative) output mode. Put P_-=(I−Π)/2. Q commutes with relative
parity. The Weyl functions of the two COM reduced operators are

    W_{Tr_rel Q}(z)           = 2 (F*F)(√2 z),
    W_{Tr_rel[Q(I⊗Π)]}(z)     = π F(z/√2)^2.

The first equality is the ordinary beam-splitter Wigner transformation
and the phase-space substitution with Jacobian 2 in the relative two
coordinates. For the second, if K is the inverse Weyl kernel of A, write
the two-mode kernel after rotation and take the COM kernel with relative
arguments v and −v (parity trace). For COM coordinate midpoint x and
difference y, the two original kernel difference arguments are
η=(y+2v)/√2 and θ=(y−2v)/√2, both with original midpoint x/√2.
Then dy dv=dη dθ/2, and the phase exp(-ipy) factors into
exp(-i(p/√2)η)exp(-i(p/√2)θ). This gives π F(x/√2,p/√2)^2 exactly.
All kernels are finite combinations of Hermite functions, so these
ordinary integrals converge. Weyl injectivity and the inner equation imply

    Tr_rel [Q(I⊗P_-)] = 0.                                     (F1)

As Q commutes with parity, this is also Tr_rel of the relative odd-odd
block; we have not incorrectly inferred that block itself is zero from its
partial trace (it need not be PSD).

Suppose rank A=r≥2. In the Bargmann realization its range is an
r-dimensional polynomial subspace. Choose a basis v_1,...,v_r with
distinct increasing degrees d_1<...<d_r, by degree-echelon elimination.
Write A=V C V* with V the injective column map of the basis and C an
invertible Hermitian r×r matrix. This is possible even for a nonorthogonal
basis. On the two-mode antisymmetric range, A⊗A has the basis expansion on
wedges v_i∧v_j, i<j, with coefficients
D_ij,kl=C_ik C_jl−C_il C_jk, with a common positive normalization
if wedge vectors are defined without 1/√2.

After B, these vectors are the polynomials in COM z and relative w

    P_ij(z,w) = v_i((z+w)/√2)v_j((z−w)/√2)
                −v_j((z+w)/√2)v_i((z−w)/√2),

up to the common wedge normalization. They are odd in w. Write
P_ij=Σ_{s odd} w^s H_ij,s(z). The w-linear coefficient is a common
nonzero scalar multiple of the Wronskian
(v_i'v_j−v_i v_j')(z/√2), of exact degree d_i+d_j−1.
For each higher odd s, deg H_ij,s≤d_i+d_j−s.
The unique maximum COM degree

    L=d_{r−1}+d_r−1

occurs only in H_{r−1,r;1}. This uses both distinct degree ordering
and the nonzero leading Wronskian coefficient d_{r−1}−d_r.

Tracing out the relative Fock mode in (F1) gives the finite polynomial
operator

    const · Σ_{i<j,k<l} D_ij,kl
                     Σ_{s odd} s! |H_ij,s><H_kl,s| = 0.

The Bargmann monomial w^s has norm² s!, explaining the exact factor.
Take its COM matrix row at monomial z^L. Only the pair p=(r−1,r)
and s=1 contribute on the left. The remaining right-vector identity
is therefore

    Σ_{k<l} conjugate(D_p,kl) H_kl,1(z) = 0.

By the minors formula this is, up to the same nonzero normalization and
variable scale, the Wronskian of the two polynomials

    u(z)=Σ_k conjugate(C_{r−1,k}) v_k(z),
    v(z)=Σ_k conjugate(C_{r,k}) v_k(z).

The corresponding rows of C are linearly independent, so these two
polynomials are linearly independent. Two complex polynomials have zero
Wronskian only if linearly dependent (the derivative of u/v vanishes on
the complement of the roots of v). Contradiction. Thus r≤1, and trace one
makes A a positive rank-one operator.

## No dimension-uniform robustness of finite-Fock rigidity

Let A be any of the separated Schwartz packet negative operators above,
and P_N the orthogonal projection onto the first N Fock vectors.
For large N, Tr(P_N A P_N)→1 and

    A_N=P_N A P_N / Tr(P_N A P_N)

is Hermitian trace-one, with a negative eigenvalue bounded away from zero
by the Rayleigh test obtained by projecting the fixed negative test
wavefunction. The Hermite truncations of Schwartz vectors converge in
the Schwartz topology, so the actual Wigner functions F_N converge in
Schwartz to F. Accordingly both convolution and pointwise square
converge in Schwartz, giving

    F_N * F_N − 2π L_2[F_N²] → 0

while these operators remain genuinely nonpositive. This does not
contradict the exact finite-Fock theorem: for each finite N the equation
is violated (and the violation must tend to zero along the sequence).
Consequently an approximate inner identity is not a uniform
trace-distance-to-positive or negative-eigenvalue control, even along
finite-dimensional oscillator truncations.

The main Appendix B disproof does not require any of these additional
consequences. They are preserved as mathematical context, not included
in the source-only Lean endpoint and not separately registered.
