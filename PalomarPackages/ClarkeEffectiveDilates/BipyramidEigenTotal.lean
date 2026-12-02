module
public import BipyramidMultiplicity
@[expose] public section
namespace ClarkeDilates
noncomputable section

theorem castMatrix_square {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ)(h:σ*σ=1):
    (σ.map (fun x:ℤ=>(x:ℝ)))*(σ.map (fun x:ℤ=>(x:ℝ)))=1:=by
  ext i j
  have H:=congrFun (congrFun h i) j
  change (∑k,σ i k*σ k j)=(1:Matrix (Fin d) (Fin d) ℤ) i j at H
  simp only [Matrix.mul_apply,Matrix.map_apply]
  calc
    _ = ((∑k,σ i k*σ k j:ℤ):ℝ) := by push_cast;rfl
    _ = (((1:Matrix (Fin d) (Fin d) ℤ) i j:ℤ):ℝ) := by rw [H]
    _ = _ := by by_cases he:i=j <;> simp [Matrix.one_apply,he]

def splitEigenspaces {d:ℕ}(M:Matrix (Fin d) (Fin d) ℝ)(h:M*M=1):
    (positiveKernel M × negativeKernel M) ≃ₗ[ℝ] (Fin d→ℝ) where
  toFun x:=x.1.val+x.2.val
  invFun z:=
    let a:Fin d→ℝ:=(1/2:ℝ) • (z+M.mulVec z)
    let b:Fin d→ℝ:=(1/2:ℝ) • (z-M.mulVec z)
    (⟨a,by
      rw [positiveKernel_iff]
      dsimp [a]
      rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,add_comm]⟩,
     ⟨b,by
      rw [negativeKernel_iff]
      dsimp [b]
      rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
      funext i
      simp [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring⟩)
  left_inv x:=by
    have hp: M.mulVec x.1.val=x.1.val:=(positiveKernel_iff _ _).mp x.1.property
    have hn: M.mulVec x.2.val= -x.2.val:=(negativeKernel_iff _ _).mp x.2.property
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;>
      simp [Matrix.mulVec_add,hp,hn,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  right_inv z:=by
    funext i
    simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_add' x y:=by funext i;simp;ring
  map_smul' r x:=by funext i;simp;ring

theorem eigenspace_multiplicity_sum {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ)(h:σ*σ=1):
    plusMultiplicity σ+minusMultiplicity σ=d:=by
  rw [plusMultiplicity_kernel,minusMultiplicity_kernel,←Module.finrank_prod]
  have H:Module.finrank ℝ (positiveKernel (σ.map (fun x:ℤ=>(x:ℝ))) ×
       negativeKernel (σ.map (fun x:ℤ=>(x:ℝ))))=Module.finrank ℝ (Fin d→ℝ):=
    (splitEigenspaces _ (castMatrix_square σ h)).finrank_eq
  rw [H,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

end
end ClarkeDilates
