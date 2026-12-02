# Finite lower witnesses and endpoint root counting

These modules formalize the lower-witness construction for Chen Wang, *Asymptotic Spectral Bounds under Odd-Girth Constraints*, arXiv:2610.05172v1, §§4.2–4.5. The lower construction and lower leading constant are due to Wang; the elementary factorization argument below replaces the higher-derivative inequality used there. It is not the new sharp upper bound.

## Actual finite signed list

Let S be the n-element set of distinct roots in (0,1) of p(t²), where p(X)=∏_{u∈S}(X−u²). Define R_S(t)=∏_{u∈S}(-1 if t≤u, otherwise 1). For t>0 away from S this is sign p(t²). For a finite signed list L define F_L(t)=∑_{x∈L} sign(x) 1_{0<t≤|x|}, with an arbitrary sign at zero (which contributes nothing).

There is a list l with all magnitudes in S, sum of squares 2∑_{u∈S}u², and F_l=R_S−1 on positive t. Induct by inserting the largest u: negate the old list and prepend two copies of −u. Below u the old product changes sign and the two copies subtract 2; above u the old product equals 1. This proves `root_jump_list` in `MomentJumpList.lean` and handles the empty set.

Take a>1, 0<b<1 and integer H≥1. Put T={u∈S:b<u}. Construct its root list m and set s=R_T(b)∈{−1,1}. The correction list (1,−sb) followed by m has signed tail exactly R_S(t) on (b,1], zero elsewhere on positive t. Indeed below b, R_T is constant s; above b, omitted lower factors equal 1. Its square sum is 1+b²+2∑_{T}u² ≤ 2(|S∩[b,1)|+1). The full list is a, then l, then H−1 copies of the correction list. It has unique entry a>1, all other magnitudes at most 1, and quadratic cost at most

    a² + 2∑_{u∈S}u² + 2(H−1)(|S∩[b,1)|+1).

Its signed tail is R_S on (0,b], H R_S on (b,1], 1 on (1,a], and zero otherwise. Importantly, this construction allows coincident jumps at b, rather than requiring b not be a root. The definition at the finitely many jump endpoints has no effect on integrals. `weighted_jump_list` is strict in `MomentJumpWeighted.lean`.

The signed tail integral is exact: for every j≥0,

    ∫_ℝ t^(2j) F_L(t) dt = (∑_{x∈L} x^(2j+1))/(2j+1).

This is simply integration of the finitely many indicators and the odd identity sign(x)|x|^(2j+1)=x^(2j+1). The minimizer's weighted sign orthogonality for j<n makes these integrals vanish. `weighted_jump_tuple` in `MomentJumpTuple.lean` converts the actual list to a Fin N tuple, with distinguished index, all moments including the first, and the exact quadratic cost. No assumption about whether lists are graph spectra is used.

## Root count without high-order Markov

Choose any u∈S∩[b,1), assuming the set is nonempty; put q=p/(X-u²). Since q has degree n−1, the actual moment identity also gives ∫ q(t²) F_L(t) dt=0 by linearity. When t<u, the sign of p(t²) is the opposite of that of q(t²); when t>u they agree. The weight is at least 1 and at most H. Thus for 0<c≤b≤u,

    ∫₀ᶜ |q(t²)| dt ≤ ∫₀ᵘ |q(t²)| dt
      ≤ ∫ᵤᵃ q(t²) F_L(t) dt ≤ H∫ᵦᵃ |q(t²)|dt.

Only finitely many root endpoints are excluded; `jump_root_balance` in `MomentLowerBalance.lean` proves the inequalities using actual Lebesgue integrals and finite signed tails.

Let δ=a²−b², and c²=a²−4δ>0. The other r=|S∩[b,1)|−1 roots in q are in [b,a]. Write q=g∏_{v∈T}(X−v²), with |T|=r. On 0≤t≤c, every factor has magnitude at least 3δ. On b≤t≤a, every factor has magnitude at most δ. In particular

    (3δ)^r ∫₀ᶜ |g(t²)|dt ≤ ∫₀ᶜ |q(t²)|dt,
    ∫ᵦᵃ |q(t²)|dt ≤ δ^r∫ᵦᵃ |g(t²)|dt.

The even polynomial h(x)=g(c²x²) has degree at most 2n. The Chebyshev-U exterior L1 estimate, after rescaling and using evenness, gives

    ∫ᶜᵃ |g(t²)|dt ≤ F ∫₀ᶜ |g(t²)|dt,
    F=(4/π)(1+log(2n+1)) exp((2n+1) arcosh(a/c)).

The latter denominator integral is strictly positive, since the nonzero polynomial has finitely many zeros and its absolute value is continuous. Canceling positive terms gives 3^r≤H F; the checked statement uses the harmless weaker 3^r≤2H F. This is `clustered_roots_bound` and `jump_root_count` in `MomentLowerRootCount.lean` and `MomentLowerCountGeneral.lean`. It avoids interpolation-remainder and Markov-brothers derivative bounds.

## Explicit asymptotic schedule

Write L=log(2n), τ=L−8log L, a=cosh(τ/(2n)), b=1−L⁴/(4n²), H=ceil(2n/L⁴), s=L²/n. For sufficiently large n, a<2, 0<s≤1/4, 0<τ≤L. The elementary cosh bound 1−1/cosh θ≤θ²/2 implies a−1≤(τ/(2n))², so δ≤2s². Consequently c²=a²−4δ≥1/2, c≥1/2 and c≤b. The identity (a−c)(a+c)=4δ shows a/c−1≤8δ≤16s². Since cosh x−1≥x²/2, arcosh(a/c)≤8s, and (2n+1)arcosh(a/c)≤24L². Also 2H≤exp(3L) and (4/π)(1+log(2n+1))≤exp(12L²). Combining, 3^r≤exp(39L²). Because log3≥1/2, r≤78L², hence |S∩[b,1)|≤79L². The empty set case is immediate.

`lower_count_eventually` in `MomentLowerCountParams.lean` checks every inequality above over all sufficiently large natural n. With the reflected-root mean bound, this yields quadratic cost (1+o(1))n and the source's asymptotic lower constant 1. The actual novel result is the matching sharp upper constant 1, formalized in the upper modules.

All seven modules listed below compiled under warnings-as-errors with Lean 4.36 and only `propext`, `Classical.choice`, `Quot.sound` in the selected theorem dependencies:

- MomentJumpList, MomentJumpWeighted, MomentJumpTuple
- MomentLowerRootCount, MomentLowerBalance, MomentLowerCountGeneral, MomentLowerCountParams
