module
public import BipyramidSymmetry
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace ClarkeDilates
noncomputable section

abbrev positiveKernel {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ):=LinearMap.ker (M-1).mulVecLin
abbrev negativeKernel {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ):=LinearMap.ker (M+1).mulVecLin

theorem positiveKernel_iff {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ)(z:Fin d→ℝ):
    z∈positiveKernel M ↔ M.mulVec z=z:=by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]

theorem negativeKernel_iff {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ)(z:Fin d→ℝ):
    z∈negativeKernel M ↔ M.mulVec z= -z:=by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.add_mulVec,Matrix.one_mulVec,add_eq_zero_iff_eq_neg]

theorem positiveKernel_extend {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ)(z:Fin d→ℝ)(w:ℝ):
    Fin.snoc z w∈positiveKernel (extendMatrix M) ↔ z∈positiveKernel M ∧ w=0:=by
  rw [positiveKernel_iff,positiveKernel_iff,extendMatrix_action]
  constructor
  · intro h
    have H:=congrFun h (Fin.last d)
    simp only [Fin.snoc_last] at H
    refine ⟨?_,by linarith⟩
    funext j
    simpa using congrFun h j.castSucc
  · rintro ⟨h,rfl⟩
    simp [h]

theorem negativeKernel_extend {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ)(z:Fin d→ℝ)(w:ℝ):
    Fin.snoc z w∈negativeKernel (extendMatrix M) ↔ z∈negativeKernel M:=by
  rw [negativeKernel_iff,negativeKernel_iff,extendMatrix_action]
  constructor
  · intro h
    funext j
    simpa using congrFun h j.castSucc
  · intro h
    funext j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp
    · simp [h]

def extendPositiveEquiv {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ):
    positiveKernel M ≃ₗ[ℝ] positiveKernel (extendMatrix M) where
  toFun z:=⟨Fin.snoc z.val 0,(positiveKernel_extend M _ _).mpr ⟨z.property,rfl⟩⟩
  invFun z:=⟨Fin.init z.val,by
    have H:=z.property
    rw [←Fin.snoc_init_self z.val,positiveKernel_extend] at H
    exact H.1⟩
  left_inv z:=by apply Subtype.ext; simp
  right_inv z:=by
    apply Subtype.ext
    have H:=z.property
    rw [←Fin.snoc_init_self z.val,positiveKernel_extend] at H
    change Fin.snoc (Fin.init z.val) 0=z.val
    rw [←H.2,Fin.snoc_init_self]
  map_add' x y:=by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  map_smul' r x:=by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp

def extendNegativeEquiv {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ):
    (negativeKernel M × ℝ) ≃ₗ[ℝ] negativeKernel (extendMatrix M) where
  toFun z:=⟨Fin.snoc z.1.val z.2,(negativeKernel_extend M _ _).mpr z.1.property⟩
  invFun z:=
    (⟨Fin.init z.val,by
      have H:=z.property
      rw [←Fin.snoc_init_self z.val,negativeKernel_extend] at H
      exact H⟩,z.val (Fin.last d))
  left_inv z:=by
    apply Prod.ext
    · apply Subtype.ext; simp
    · simp
  right_inv z:=by apply Subtype.ext; exact Fin.snoc_init_self _
  map_add' x y:=by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  map_smul' r x:=by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp

theorem plusMultiplicity_kernel {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):
    plusMultiplicity σ=Module.finrank ℝ (positiveKernel (σ.map (fun x:ℤ=>(x:ℝ)))):=by
  have h:=LinearMap.finrank_range_add_finrank_ker ((σ.map (fun x:ℤ=>(x:ℝ)))-1).mulVecLin
  rw [←Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  change ((σ.map (fun x:ℤ=>(x:ℝ)))-1).rank+
    Module.finrank ℝ (positiveKernel (σ.map (fun x:ℤ=>(x:ℝ))))=d at h
  unfold plusMultiplicity
  omega

theorem minusMultiplicity_kernel {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):
    minusMultiplicity σ=Module.finrank ℝ (negativeKernel (σ.map (fun x:ℤ=>(x:ℝ)))):=by
  have h:=LinearMap.finrank_range_add_finrank_ker ((σ.map (fun x:ℤ=>(x:ℝ)))+1).mulVecLin
  rw [←Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  change ((σ.map (fun x:ℤ=>(x:ℝ)))+1).rank+
    Module.finrank ℝ (negativeKernel (σ.map (fun x:ℤ=>(x:ℝ))))=d at h
  unfold minusMultiplicity
  omega

theorem extend_plusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):
    plusMultiplicity (extendMatrix σ)=plusMultiplicity σ:=by
  rw [plusMultiplicity_kernel,plusMultiplicity_kernel,extendMatrix_cast]
  exact (extendPositiveEquiv _).finrank_eq.symm

theorem extend_minusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):
    minusMultiplicity (extendMatrix σ)=minusMultiplicity σ+1:=by
  rw [minusMultiplicity_kernel,minusMultiplicity_kernel,extendMatrix_cast,←(extendNegativeEquiv _).finrank_eq,Module.finrank_prod,Module.finrank_self]

end
end ClarkeDilates
