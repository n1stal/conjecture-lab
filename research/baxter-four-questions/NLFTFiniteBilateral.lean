module
public import NLFTSubcritical
public import NLFTNativeSequence

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The finite physical potential on its original sites 0,...,N.
All sites (including zeros) occur in the same native list used in the
ordered product. -/
def nativeFinite (F:ℤ→ℂ)(N:ℕ):Laurent :=
  nativePotential (intervalList F 0 (N+1))

lemma nativeFinite_coef (F:ℤ→ℂ)(N:ℕ)
    (hs:∀ k:ℤ,(k<0∨(N:ℤ)<k)→F k=0)(k:ℤ):
    coef (nativeFinite F N) k=F k := by
  by_cases hk:0≤k ∧ k≤(N:ℤ)
  · have ht:((k.toNat:ℕ):ℤ)=k:=Int.toNat_of_nonneg hk.1
    have hn:k.toNat<N+1:=by omega
    have hm:(k,F k)∈intervalList F 0 (N+1) := by
      unfold intervalList
      apply List.mem_map.mpr
      exact ⟨k.toNat,List.mem_range.mpr hn,by simp [ht]⟩
    exact nativePotential_member _ (ordered_interval F 0 (N+1)) _ hm
  · have ho:k<0∨(N:ℤ)<k:=by omega
    rw [hs k ho]
    exact nativePotential_absent _ k (by
      intro x hx he
      have hx':=mem_interval F 0 (N+1) x hx
      omega)

lemma nativeFinite_l2_apply (F:ℤ→ℂ)(N:ℕ)
    (hs:∀ k:ℤ,(k<0∨(N:ℤ)<k)→F k=0)(k:ℤ):
    l2Emb (nativeFinite F N) k=F k := by
  rw [l2Emb_apply,nativeFinite_coef F N hs]

/-- Exact l¹ mass, not an estimate by the finite transfer factor list. -/
theorem nativeFinite_mass (F:ℤ→ℂ)(N:ℕ):
    Wnorm (nativeFinite F N)=blockMass F 0 (N+1) := by
  unfold nativeFinite
  rw [nativePotential_mass _ (ordered_interval _ _ _),listMass_interval]

theorem nativeFinite_l1_mass (F:ℤ→ℂ)(N:ℕ):
    (∑' k:ℤ,‖l2Emb (nativeFinite F N) k‖)=blockMass F 0 (N+1) := by
  simp only [l2Emb_apply]
  rw [finite_l1_actual,nativeFinite_mass]

lemma finite_bilateral_block_zero (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ)
    (h:∀k:ℤ,lo≤k→k<lo+(n:ℤ)→F k=0):
    block s F lo n=pairOne := by
  induction n with
  | zero=>exact block_zero s F lo
  | succ n ih=>
    rw [block_succ,ih (fun k hk hlt=>h k hk (by omega))]
    rw [h (lo+(n:ℤ)) (by omega) (by omega),transfer_zero,pairMul_one]

/-- Exact eventual equality of the genuine centered bilateral products
and the finite native product. Both added ends consist of identity
transfers, independently of the complex amplitudes. -/
theorem nativeFinite_bilateral (F:ℤ→ℂ)(N J:ℕ)(hJ:N≤J)
    (hs:∀ k:ℤ,(k<0∨(N:ℤ)<k)→F k=0):
    bilateralPair (l2Emb (nativeFinite F N)) J=block .compact F 0 (N+1) := by
  have hfun:(fun k:ℤ=>l2Emb (nativeFinite F N) k)=F :=
    funext (nativeFinite_l2_apply F N hs)
  have hlen:2*J+1=J+((N+1)+(J-N)):=by omega
  unfold bilateralPair
  rw [hfun,hlen,block_add]
  rw [show -(J:ℤ)+(J:ℤ)=0 by ring,block_add]
  rw [finite_bilateral_block_zero .compact F (-(J:ℤ)) J
    (fun k _ hk=>hs k (Or.inl (by omega)))]
  rw [finite_bilateral_block_zero .compact F (0+((N+1:ℕ):ℤ)) (J-N)
    (fun k hk _=>hs k (Or.inr (by omega)))]
  rw [one_pairMul,pairMul_one]

/-- Literal actual bilateral transform of each finite compact
potential.  The convergence statement is in the Fourier lp2 model. -/
theorem nativeFinite_actual_compact (F:ℤ→ℂ)(N:ℕ)
    (hs:∀ k:ℤ,(k<0∨(N:ℤ)<k)→F k=0)(p:LoopPair)
    (hp:block .compact F 0 (N+1)=p):
    ActualCompactNLFT (l2Emb (nativeFinite F N)) (l2Emb p.a) (l2Emb p.b) := by
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨N,?_⟩
    intro J hJ
    rw [nativeFinite_bilateral F N J hJ hs,hp,dist_self]
    exact hε
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨N,?_⟩
    intro J hJ
    rw [nativeFinite_bilateral F N J hJ hs,hp,dist_self]
    exact hε

/-- The corresponding finite ordered sequence in the same coefficient
model as the original finite transform. -/
theorem nativeFinite_actual_finite (s:Mode)(F:ℤ→ℂ)(N:ℕ)
    (ha:∀ k,Admissible s (F k))(p:LoopPair)(hp:block s F 0 (N+1)=p):
    ActualFiniteNLFT s (nativeFinite F N) p := by
  refine ⟨intervalList F 0 (N+1),native_represents _ (ordered_interval _ _ _),?_,hp.symm⟩
  intro x hx
  rw [(mem_interval F 0 (N+1) x hx).2.2]
  exact ha _

#print axioms nativeFinite_coef
#print axioms nativeFinite_l1_mass
#print axioms nativeFinite_bilateral
#print axioms nativeFinite_actual_compact
#print axioms nativeFinite_actual_finite
end BaxterNLFT
end

