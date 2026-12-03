# Independent mathematical and source audit of the exact PPT-assisted platypus theorem
3 December 2026 UTC. PASS. No heavy formal replay or human peer review.

Reviewed `PLATYPUS-PPT-ASSISTED-EXACT-20261203.md` SHA
a16b2542c7c0b0132c194b01ef43b1f0a5a69a1e4326fdb8870d84643c3f4b47,
and its accompanying Rains note.

## Definitions and exact source scope

- Leditzky–Leung–Siddhu–Smith–Smolin arXiv:2202.08380v2, Eq. 120,
  https://arxiv.org/html/2202.08380v2#S7.SS2: the actual symmetric
  dimension-d=m+1 channel is the stated V under input/output flag-basis
  relabeling. Eq. 30 is the nonsymmetric family; this theorem concerns
  the symmetric family only.
- Berta–Wilde arXiv:1709.04907v2 Fig.1, pp.2 and 5,
  https://arxiv.org/pdf/1709.04907: the adaptive PPT-P model starts
  from PPT states and intersperses actual uses with bipartite channels
  whose input/output Bob transposition is itself a channel. The
  theorem uses this complete PPT-preserving property, not ordinary
  PPT-state preservation. The model allows arbitrary finite references,
  ancillas and LOCC operations, so the converse and entanglement
  generation achievability match the model.
- Fang–Fawzi arXiv:1909.05758 Def.10/11, Eqs.57–61,
  https://arxiv.org/pdf/1909.05758: Rains minimizes the chosen divergence
  over positive comparators of partial-transpose trace norm at most one,
  and its channel version maximizes the Rains value of actual channel
  outputs on purifications. The accompanying argument respects this
  normalization, and any divergence statement must use the specified
  unnormalized-comparator convention.

## Proof audit

1. Isometry V maps flag to the uniform diagonal entangled vector and
   every label i to flag times environment i. Tracing the environment
   gives diagonal map D and cross entries M(X)_{if}=X_{fi}/sqrt(m).
   Transposing swaps cross entries back. The claimed split P-Q holds on
   all complex matrices—not just real/Hermitian inputs—and both maps
   are CP. D is trace preserving; P and Q trace scales are respectively
   1+1/(2sqrt(m)) and 1/(2sqrt(m)). For arbitrary reference R and Hermitian
   H=A-B, the positive decomposition of (id⊗TM)(H) has trace budget
   (1+1/sqrt(m)) Tr(A+B). Minimize over the positive/negative spectral
   parts to get the all-reference trace norm bound.

2. When an Alice register is passed through M and transferred to Bob,
   the newly transposed register inserts T_B, while old-Bob transpose
   commutes with the input-local channel. Other arbitrary reference
   factors remain untouched by the channel. Every intervening
   completely PPT-preserving map gives a positive trace-preserving
   map on the partially transposed Hermitian matrices, hence contracts
   trace norm. The initial PPT budget is exactly one. Induction yields
   C^r. Swap operator has norm one and is K Phi_K^Γ, so final overlap is
   at most C^r/K and at most one. No parallel-only assumption.

3. Direct Stinespring evaluation of the displayed normalized input chi
   yields environment-i component v_i/sqrt(m), giving the actual
   output omega=P_S/m. The orthonormal symmetric and antisymmetric
   cross-pair basis diagonalizes W with eigenvalues one and
   κ(1-1/sqrt(m)) in [0,1], and complement eigenvalue zero. The PT of
   cross offdiagonal K_cross is sqrt(m)(|ff><Omega|+h.c.), where Omega
   is unit and orthogonal to the cross basis and ff. Thus W^Γ consists
   of the disjoint cross identity block, exchange block of eigenvalues
   +κ,-κ, and zero. Its norm is κ exactly, including m=1. Tensor grouping
   is only a permutation of wires; both positivity and norm identities
   survive all copies. Tr(W^⊗r omega^⊗r)=1.

4. For K≥2, Q_test=f W^⊗r is effect with ||Q_test^Γ||∞≤1/K.
   The distillation map is CPTP. On the symmetric/antisymmetric output
   ranges of swap, its conjugation by both Bob transposes has
   positive-effect coefficients [I+K Q_test^Γ]/[K(K+1)] and
   [I-K Q_test^Γ]/[K(K-1)], respectively. I independently expanded
   these from Q/K+(I-Q)/(K(K+1)) and
   -Q/K+(I-Q)/(K(K-1)). Each coefficient is PSD by the norm bound.
   Preparation P± is PSD (need not individually be normalized); a
   positive-effect positive-prepare term is CP by its positive Choi
   matrix. The sum is trace preserving by transpose trace invariance.
   Thus achievability uses a completely PPT-preserving physical
   channel, not an ordinary PPT-preserving surrogate. K=1 trivial.

5. Output overlap f gives exact maximal fidelity at every r,K. If
   K≤C^r the output is the pure maximally entangled state exactly,
   by PSD trace one and overlap one. Free classical communication
   teleports exactly that K-dimensional system. For f<1 the explicitly
   isotropic output is a Weyl-mixture resource whose teleportation
   entanglement fidelity is f. Conversely any transmission protocol
   can prepare Phi_K locally at Alice then transmit one half, so the
   entanglement-generation upper applies. Largest zero-error
   dimension is floor(C^r). For any asymptotic rate strictly over
   log₂ C the bound tends exponentially to zero, below it exact
   codes exist; same threshold for ordinary assisted and
   zero-error capacities. This is *not* unassisted or LOCC-only
   capacity.

6. Companion Rains support inequality follows W^⊗r≥P_S^⊗r and
   ||(W^⊗r)^Γ||∞=κ^r. Two-outcome support measurement of omega gives
   probability one there. For every comparator of PT norm≤1 its
   support mass is ≤κ^r, so the classical relative divergence is
   ≥r ln C. Scaling comparator κ^r omega^⊗r is feasible because
   ||omega^Γ||₁=1+1/sqrt(m), directly by the same disjoint blocks,
   and attains. Data-processing versions use the stated convention.
   Arbitrary reference-output Rains upper uses the exact same
   all-reference PT budget and scaled output comparator. Hence exact
   state and channel Rains values over every tensor power. The
   additional weighted balanced-state one-copy variational form is
   also valid: phase-appropriate ff/label diagonal exchange test
   gives norm≥sum(d_i)+2||c||₂, and triangle yields ≥sum x_i+||x||₂;
   support-diagonal comparator attains. Do not infer asymmetric
   channel capacity from that separate state optimization.

No gap identified. The main theorem is an exact assisted communication
capacity/fidelity result, supported by the standard prior Rains and
PPT-distillation machinery and the original channel. No independent
priority guarantee, no assertion that unrestricted spin alignment,
unassisted capacity, or LOCC-only capacity was solved.
