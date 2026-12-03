# Exact all-block relative entropy of entanglement

3 December 2026 UTC. Mathematical corollary independently identified
by APPT Max during the PASS audit of exact cross-state manuscript
SHA aa3d6f94b549d975e04a676bda2efbd4203e3f6a02a9ad3a6f9cdd62c0ab8c4a.
No new Lean endpoint, no external publication.

For omega=Σ_i |sqrt(alpha_i)|f,i>+sqrt(b_i)|i,f>〉〈...| as defined
in the audited manuscript, write C=Σ_i J(alpha_i+b_i,b_i).
Then both ordinary relative entropies of entanglement satisfy exactly
    E_R^PPT(omega^tensorN) = E_R^SEP(omega^tensorN) = N C
for every integer N>=1. Here the comparator sets consist of
normalized PPT and normalized separable states, respectively,
and logs use natural units. In particular both quantities are
additive on the tensor powers of each such cross state.

Proof. For every eta>0, the actual typical support effect Q
of audited Eq(19) has p_N=Tr(Q omega^tensorN)->1 while
Tr(Q sigma)<=D_N exp[-N(C-eta)] for EVERY normalized PPT
state sigma. Binary data processing of relative entropy gives
    D(omega^tensorN || sigma)
      >= p_N [N(C-eta)-ln D_N] - h_2(p_N).
If the upper bound on comparator probability exceeds one,
the inequality remains a valid weaker bound; for C=0 trivial.
Taking infimum over PPT sigma, dividing by N, then limit
inferior and eta->0 yields >=C.

For the matching explicit upper choose the separable diagonal
comparator
    tau=Σ_i (alpha_i P_fi+b_i P_if).
The support of omega is contained in that of tau, including
zero-probability branches, and the nonzero eigenvalues of
omega are p_i=alpha_i+b_i. The diagonal log expectation gives
    D(omega||tau)=Σ_i [p_i ln p_i-alpha_i ln alpha_i-b_i ln b_i]
                  =C.
Tensor products of tau give E_R^SEP(omega^tensorN)<=N C.
The PPT comparator set contains the separable one, giving the
same upper for PPT. Tensor product of PPT states remains PPT
and relative entropy adds on products, so E_R^PPT is subadditive
on copies. If the value at some fixed N were less than N C,
choose a comparator arbitrarily close to that value and repeat
it at every multiple, contradicting the liminf lower above.
Thus E_R^PPT=N C for every N, and the separable sandwich gives
the identical exact equality for SEP.

Together with the audited Theorems A–C,
    E_D,PPT = Rains_regularized = D
        <= E_R^PPT = E_R^SEP = E_C,PPT = E_C,LOCC = C,
strict precisely when two or more distinct branches have
alpha_i b_i>0. For balanced states, the Rains relative entropy
itself is additive and equals D, so the entire regularized chain
has exact single-letter endpoints. This resolves the values
for the exact cross family, not a general equality of
distillable entanglement and (regularized) Rains; Lami's recent
Werner gap remains valid. The original rank-two uniform case
and the use of the support certificate are explicitly credited
to Wang–Duan 2017 Eq(1)–(4), Prop2/3 (arXiv:1606.09421v3).
