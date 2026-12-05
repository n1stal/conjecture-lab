module
public import NormingSynthesis

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Matrix
open scoped BigOperators Matrix

/-- Each discrete analysis coefficient is a genuine scalar linear map. -/
def coefficientLinear {N M : ℕ} (g : ModeKind) (k : ℕ) :
    (Ambient N M → ℂ) →ₗ[ℂ] ℂ where
  toFun v := coefficient g M k (fun a=>v (Sum.inr a))
  map_add' v w := by
    simp only [coefficient,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [coefficient,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

def lowSpace {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (D : ℕ) :
    Submodule ℂ (Ambient N M → ℂ) :=
  (Polynomial.degreeLT ℂ (D+1)).map (ambientLinear (M:=M) g nodes)

/-- Orthogonal low modes span the actual evaluated polynomial space. -/
theorem lowSpace_eq_span {N M D : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (hDM : 4*D<M) :
    lowSpace (M:=M) g nodes D =
      Submodule.span ℂ (Set.range (fun k : Fin (D+1)=>modeVec (M:=M) g nodes k.val)) := by
  classical
  let u : Fin (D+1) → Ambient N M → ℂ := fun i=>modeVec g nodes i.val
  let F : (Ambient N M → ℂ) →ₗ[ℂ] (Fin (D+1) → ℂ) :=
    LinearMap.pi (fun k : Fin (D+1)=>coefficientLinear g k.val)
  have hF : F ∘ u = ⇑(Pi.basisFun ℂ (Fin (D+1))) := by
    funext i k
    change coefficient g M k.val (fun a=>mode g i.val (gridAngle M a)) =
      (Pi.basisFun ℂ (Fin (D+1)) i) k
    rw [coefficient_mode_orthogonal g M k.val i.val hM
      (by have := k.isLt; omega) (by have := i.isLt; omega),
      Pi.basisFun_apply]
    by_cases h : k=i
    · subst k
      simp
    · have hh : k.val≠i.val := fun he=>h (Fin.ext he)
      rw [ite_eq_right hh, Pi.single_eq_of_ne h]
  have hu : LinearIndependent ℂ u := by
    apply LinearIndependent.of_comp F
    rw [hF]
    exact (Pi.basisFun ℂ (Fin (D+1))).linearIndependent
  have hspan : Submodule.span ℂ (Set.range u) ≤ lowSpace (M:=M) g nodes D := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    exact modeVec_mem_low g nodes (by have := i.isLt; omega)
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range u))=D+1 := by
    rw [finrank_span_eq_card hu,Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_le hspan
    (hdim.symm ▸ low_finrank_le (M:=M) (D:=D) g nodes)).symm

/-- The low synthesis image stays in the native low-degree space. -/
theorem lowMatrix_mulVec_mem {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (v : Ambient N M → ℂ) :
    (lowMatrix (M:=M) g nodes D r).mulVec v ∈ lowSpace g nodes D := by
  classical
  let L : ℕ → ℕ → ℕ → ℕ := fun s a b => D-offset (scale r s) a b
  have he : (lowMatrix (M:=M) g nodes D r).mulVec v =
      ∑ s ∈ Finset.range (bandCount D r), ∑ a ∈ Finset.range (scale r s),
        ∑ b ∈ Finset.range (scale r s),
          (termWeight (scale r s) * coefficient g M (L s a b)
            (fun z=>v (Sum.inr z))) • modeVec (M:=M) g nodes (L s a b) := by
    funext y
    rw [lowMatrix,bandMatrix_mulVec]
    simp only [weightedSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,L]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.smul_mem
  exact modeVec_mem_low g nodes (by dsimp [L]; omega)

/-- Every coefficient strictly above the cutoff vanishes on the full native
low-degree evaluation subspace. -/
theorem coefficient_kills_low {N M D k : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (hDM : 4*D<M) (hk : D<k) (hk' : k≤2*D)
    {v : Ambient N M → ℂ} (hv : v∈lowSpace g nodes D) :
    coefficient g M k (fun a=>v (Sum.inr a))=0 := by
  classical
  have hker : lowSpace (M:=M) g nodes D ≤ LinearMap.ker (coefficientLinear (N:=N) (M:=M) g k) := by
    rw [lowSpace_eq_span g nodes hM hDM]
    apply Submodule.span_le.mpr
    rintro u ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change coefficient g M k (fun a=>mode g i.val (gridAngle M a))=0
    rw [coefficient_mode_orthogonal g M k i.val hM (by omega) (by have := i.isLt; omega)]
    exact ite_eq_right (by have := i.isLt; omega)
  exact LinearMap.mem_ker.mp (hker hv)

/-- High synthesis annihilates the entire low-degree evaluation space. -/
theorem highMatrix_kills_low {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (hDM : 4*D<M)
    {v : Ambient N M → ℂ} (hv : v∈lowSpace g nodes D) :
    (highMatrix (M:=M) g nodes D r).mulVec v=0 := by
  funext y
  rw [highMatrix,bandMatrix_mulVec,Pi.zero_apply,← weightedSum_zero D r]
  apply weightedSum_congr_band
  intro s hs a ha b hb
  have h := band_frequency_bounds hs ha hb (D:=D) (r:=r)
  rw [coefficient_kills_low g nodes hM hDM (by omega) h.2.2.2 hv,mul_zero]

end ErdosDiscreteNorm
