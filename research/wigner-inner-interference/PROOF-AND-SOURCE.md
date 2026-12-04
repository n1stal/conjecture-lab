# The inner-interference identity does not characterize physical Wigner functions

Private mathematical checkpoint, 4 December 2026. Complete mathematical counterexample independently audited by Bell and APPT research workers. Source-only formalization under development; **not** a Lean verification receipt or public first-priority claim.

## Literal published target

Zacharie Van Herstraeten and Nicolas J. Cerf, *Wigner entropy conjecture and the interference formula in quantum phase space*, Phys. Rev. A **112**, 062207 (3 Dec 2025), [DOI 10.1103/1ftk-dm7l](https://doi.org/10.1103/1ftk-dm7l), [publisher PDF](https://journals.aps.org/pra/pdf/10.1103/1ftk-dm7l), Appendix B p.062207-10; also [arXiv:2411.05562v2](https://arxiv.org/pdf/2411.05562v2), Appendix B p.11. Both exact versions ask whether a real-valued normalized phase-space function F satisfying

    F * F = 2π L_2[F²],        L_2[G](z) = G(z/2)/4

must be the Weyl transform of a positive-semidefinite operator. This is the published necessary-to-sufficient physicality question, not the Wigner entropy conjecture itself. The authors' later 2026 entropy counterexample (arXiv:2609.24670) addresses a different question. We use the authors' exact general cross interference formula (19), credited there to signal-analysis work of Janssen, and standard Fourier inversion. We also give a direct integral derivation of (19) for our compact smooth waves.

We disprove the implication with actual real normalized Schwartz functions coming from finite-rank Hermitian trace-one operators. Their negative quadratic forms are explicit. Moreover the trace norm of such nonphysical operators can be arbitrarily large even though their phase-space squares and convolution squares exactly match those of pure states.

## 1. Normalization and actual Weyl kernels

Use the convention [x,p]=i, and for real compact smooth waves f,g define the actual complex cross-Wigner function

    W_{fg}(x,p) = (1/(2π)) ∫_R exp(-i p y) f(x+y/2) g(x-y/2) dy.       (1)

This is the Weyl transform of |f><g| for real waves. Changing the conventional sign of p or swapping the two arguments gives the same real Hermitian construction. Finite sums of such kernels are Schwartz: the position kernel is compact smooth in both variables after a linear change of variables, and its partial Fourier transform preserves Schwartz class.

Fourier inversion in p gives the actual inverse Weyl kernel

    K_F(u,v) = ∫_R exp(i p (u-v)) F((u+v)/2,p) dp.                     (2)

For F=W_{fg}, this equals f(u)g(v). In particular ∫_{R²} W_{fg}=∫ f(x)g(x)dx. Also W_{gf} is the complex conjugate of W_{fg}, by y→−y. These are ordinary absolutely convergent integrals for the smooth compact waves here, not symbolic phase-space proxies.

A density operator's inverse Weyl quadratic form is nonnegative on all test wavefunctions. The explicit inverse kernel (2) recovers a finite-rank operator here, so producing a negative integral ⟨v,K_F v⟩ disproves physicality independently of any possible representation of F.

## 2. Pairwise separated packets

Fix a nonzero real smooth bump b supported in (−1,1), normalized in L². For an integer n≥3 choose q_i=10·3^i, i=0,…,n−1, and f_i(t)=b(t−q_i). They are orthonormal by disjoint support and translation invariance.

The Wigner cross term W_{ij}=W_{f_i f_j} is zero unless

    |x−(q_i+q_j)/2| < 1.                                               (3)

Indeed, if its integrand is nonzero then both f_i(x+y/2) and f_j(x−y/2) are nonzero, and averaging the two arguments gives (3). Unordered sums q_i+q_j are distinct, by uniqueness of base-three digits (a repeated index gives digit 2). The centers in (3) therefore have distance at least 5 for different unordered pairs. Their support strips are disjoint. Precisely,

    W_{ij}(z) W_{kl}(z)=0 unless {i,j}={k,l} as multisets.              (4)

All diagonal terms have separate strips too.

## 3. Exact sign ambiguity

Let S be any real symmetric n×n matrix of signs ±1 with diagonal entries 1. Define the Hermitian finite-rank operator

    A = (1/n) Σ_{i,j} S_ij |f_i><f_j|,

and its actual Weyl transform

    F = (1/n) Σ_{i,j} S_ij W_ij.

Since W_ji=conj(W_ij) and S symmetric, F is real. Orthonormality and (2) give trace A=∫ F=1. Further Tr A²=1 because Σ S_ij²=n². Compare the pure state ψ=(Σ_i f_i)/√n, whose Wigner function is

    W_ψ = (1/n) Σ_{i,j} W_ij.

At every position x, (4) implies that only a single unordered-pair strip is active; the two orientations in that strip carry the same sign. Consequently F(z)²=W_ψ(z)² pointwise, even when both vanish.

The cross interference identity (source Eq.19) says

    W_ij * W_kl = 2π L_2[W_kj W_il].                                  (5)

One can apply (5) directly to our finite sums. Expand:

    F*F = (2π/n²) L_2[Σ_{i,j,k,l} S_ij S_kl W_kj W_il].

If a product W_kj W_il is nonzero, (4) forces the unordered pairs {k,j}={i,l}. There are only two cases:
- k=i and j=l: S_ij S_kl=S_ij²=1;
- k=l and j=i: both factors are diagonal, hence =1.

Thus all contributing coefficients equal 1. The same expansion with S replaced by the all-one matrix is W_ψ*W_ψ, so

    F*F = W_ψ*W_ψ = 2π L_2[W_ψ²] = 2π L_2[F²].

This is the literal inner-interference identity, at all points.

For a self-contained direct derivation of (5) with the sign convention (1), fix z=(x,p) and first integrate convolution in momentum v at position u. Write K_{ij,u}(y)=f_i(u+y/2)f_j(u-y/2). One-dimensional Fourier convolution on Schwartz functions, with p/(2π) frequency scaling, gives

    ∫ W_ij(u,v) W_kl(x-u,p-v) dv
      = (1/(2π)) ∫ exp(-ipy) K_{ij,u}(y) K_{kl,x-u}(y) dy.

Now integrate u and set s=u+y/2, t=u−y/2, a bijective linear change of determinant −1. The integrand separates into
    [exp(-ips) f_i(s) f_l(x-s)] [exp(ipt) f_j(t) f_k(x-t)].
The two integrals are π exp(−ipx/2) W_il(x/2,p/2) and π exp(ipx/2) W_kj(x/2,p/2), respectively, by the affine substitutions s=(x+y)/2 and t=(x−y)/2. Their phases cancel. The result is (π/2) W_il(z/2)W_kj(z/2), exactly (5). All changes of order are justified by Schwartz integrability and compact support. The determinant-one step can equivalently be done by two one-dimensional affine substitutions, with a Fubini swap between them.

## 4. Full counterexample and unbounded negativity

Already take n=3 and

    S = [[1,1,1],[1,1,-1],[1,-1,1]].

The vector v=(−1,1,1) satisfies Sv=−v. In the actual Hilbert space take φ=−f_0+f_1+f_2. Its norm squared is 3, and (2) yields

    ⟨φ,Aφ⟩ = (1/3) vᵀ S v = −1.

Thus A is not positive semidefinite and its actual, normalized, real Schwartz Weyl transform is not an acceptable Wigner function. Nevertheless it satisfies exactly the required identity. This answers the full Appendix B question negatively, without any finite-dimensional phase-space replacement.

For the stronger family, index n=2^(2r)=4^r packets by the elements of the 2r-dimensional binary vector space. Let B be a nondegenerate alternating bilinear form, and set S_xy=(−1)^B(x,y). In characteristic two an alternating bilinear form is symmetric, its diagonal values are zero, and character orthogonality gives S²=n I. The preceding construction applies. Each eigenvalue of A=S/n on its n-dimensional range has magnitude 1/√n, so ||A||_1=√n and Tr A=1. The sum of the magnitudes of negative eigenvalues is (√n−1)/2, unbounded as r increases. Each member still has the exact inner identity and the same phase-space square as an actual pure state.

The optional further fact that the squared characteristic functions agree follows from the p-Fourier transform: cross term (i,j) is supported on the displacement strip around q_i−q_j. Every nonzero ordered difference is distinct (unique 3-adic valuation determines the smaller exponent; the sign and residual determine the larger). The strips are pairwise disjoint; the common zero-displacement strip comprises only diagonal coefficients, all unchanged. Thus the sign changes preserve the squared Fourier transform as well. This also provides a second proof of the convolution equality.

## 5. Scope, provenance and verification plan

The exact final journal source still describes the physicality implication as an open question. The published article also gives formula (19); we use and credit that formula, with a self-contained derivation above. A bounded search on 4 Dec 2026 for the exact phrase/question, the paper DOI/arXiv identifier, and post-publication physicality counterexamples did not find an independent explicit equal-interference nonphysical construction. This does not prove priority. This is not a claim about nonnegative Wigner entropy or arbitrary beam-splitter state extremality.

For formal verification the smallest literal counterexample is n=3. Use q=0,10,30 or q_i=10*3^i, real smooth compact normalized bump and genuine Lebesgue integrals on R². Prove the inverse Weyl kernel from stock Mathlib one-dimensional Schwartz Fourier inversion; prove (5) using its exact convolution theorem and affine integral/Fubini identities above. The actual integrability and realness conditions must be proved, not postulated. Finally the finite sign algebra and exact negative test are rational finite identities. Any source-only intermediate with analytic assumptions is explicitly conditional until those assumptions are discharged by the actual compact-support construction.
