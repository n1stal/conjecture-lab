# Exact max-Rains information and its strict assisted-capacity gap

3 December 2026 UTC. Direct mathematical consequence, not a separate
kernel-verified entropy endpoint or separate publication. Main all-profile
physical capacity formula and strong converse are strict; retain exact
scope and prior credit in the grouped paper.

Berta–Wilde arXiv:1709.04907, Eqs(21)–(23), define
R_max(ρ)=inf_{σ≥0,||σ^Γ||₁≤1} log inf{t>0:ρ≤tσ}, and channel R_max
as the maximum over pure reference-input states with reference of input
dimension. Here logs are natural; their units are bits. Their Eqs(24)–(27)
give equivalent SDPs and their Proposition 1 gives the amortization
inequality. This is the standard adaptive PPT-P strong-converse upper.

For the general O_q family, put M=max_i q_i and C=1+sqrt(M).
Then for every N≥1,
    R_max(O_q^{⊗N}) = N log C.
Consequently the exact adaptive PPT-preserving-assisted capacity
proved in the main theorem is strictly less than the max-Rains
single-letter and regularized bounds whenever q is nonuniform on
its positive support.

Upper: Wu–Zhao–Ma arXiv:2505.24661, Thm1/Eq6 and Appendix,
give ||T O_q||_diamond≤C. Diamond multiplicativity gives the
tensor-power bound. For any normalized channel output ρ, the
comparator σ=ρ/||ρ^Γ||₁ is positive and its PT norm is one, so
R_max(ρ)≤log||ρ^Γ||₁≤N log C.

Lower: choose label i with q_i=M and pure local reference-input
χ=(|ff>+|ii>)/sqrt2. The actual output on reference:Bob has
diagonal cross weights q_j/2 at |fj>,1/2 at |if>, and only
offdiagonal pair sqrt(M)/2 between |fi> and |if>.
Set B=P_cross+|fi><if|+|if><fi|. This is positive (one 2×2
block has eigenvalues 2,0, and others 1,1). Its partial transpose
is P_cross+|ff><ii|+|ii><ff|, hence operator norm one. The actual
output ω satisfies Tr(Bω)=1+sqrt(M). For any σ in the Rains set
and t>0 with ω≤tσ,
    Tr(Bω)≤t Tr(Bσ)=t Tr(B^Γ σ^Γ)≤t.
Thus t≥C. Tensor N copies of χ and B: B^{⊗N}≥0, the PT
operator norm remains one, and its expectation is C^N. This
proves the lower for every block size without assuming additivity.

Combine with the prior-comparison concavity proof: writing
x=λ/T and r_i=max(1,q_i/λ), log(1+x)=Σq_i log r_i≤
log(1+M/x), strictly when q is nonuniform on the positive
support. Thus R_PPT < R_max exactly in that case. The uniform
resource state has prior rank-two Wang–Duan result; no novelty
claim for that case.

This makes the gap explicit for every nonuniform profile, not
merely a comparison with an unoptimized SDP upper bound. It does
not claim a gap from the regularized Umegaki Rains information
or all divergences, nor state unassisted or LOCC-only capacity.
Prior-art searches are targeted, not exhaustive.

Primary references:
Berta–Wilde https://arxiv.org/pdf/1709.04907 (Eqs21–27),
Wu–Zhao–Ma https://arxiv.org/abs/2505.24661,
Wang–Duan https://arxiv.org/abs/1606.09421v3.
