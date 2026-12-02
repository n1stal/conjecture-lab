module
public import ClarkeGenericBridge
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def sigmaReal : Matrix (Fin 7) (Fin 7) ℝ := exampleSigma.map fun x:ℤ=>(x:ℝ)

theorem sigmaReal_action (z:Fin 7→ℝ):
    sigmaReal.mulVec z=![z 3,z 4,z 5,z 0,z 1,z 2,z 6] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,sigmaReal,exampleSigma,swapIndex,Fin.sum_univ_succ]

abbrev plusKer := LinearMap.ker (sigmaReal-1).mulVecLin
abbrev minusKer := LinearMap.ker (sigmaReal+1).mulVecLin

theorem plusKer_iff (z:Fin 7→ℝ):
    z∈plusKer ↔ z 0=z 3 ∧ z 1=z 4 ∧ z 2=z 5 := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,sigmaReal_action]
  constructor
  · intro h
    exact ⟨(congrFun h 0).symm,(congrFun h 1).symm,(congrFun h 2).symm⟩
  · rintro ⟨h0,h1,h2⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2]

theorem minusKer_iff (z:Fin 7→ℝ):
    z∈minusKer ↔ z 3= -z 0 ∧ z 4= -z 1 ∧ z 5= -z 2 ∧ z 6=0 := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.add_mulVec,Matrix.one_mulVec,sigmaReal_action]
  constructor
  · intro h
    have h0:=congrFun h 0;have h1:=congrFun h 1;have h2:=congrFun h 2;have h6:=congrFun h 6
    simp at h0 h1 h2 h6
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h0,h1,h2,h6⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2,h6]

def plusEquiv : (Fin 4→ℝ) ≃ₗ[ℝ] plusKer where
  toFun z:=⟨![z 0,z 1,z 2,z 0,z 1,z 2,z 3],by rw [plusKer_iff]; simp⟩
  invFun z := ![z.val 0,z.val 1,z.val 2,z.val 6]
  left_inv z := by funext i;fin_cases i <;> rfl
  right_inv z := by
    apply Subtype.ext
    have ⟨h0,h1,h2⟩:=(plusKer_iff z.val).mp z.property
    funext i
    fin_cases i <;> simp [h0,h1,h2]
  map_add' x y := by apply Subtype.ext;funext i;fin_cases i <;> rfl
  map_smul' r x := by apply Subtype.ext;funext i;fin_cases i <;> rfl

def minusEquiv : (Fin 3→ℝ) ≃ₗ[ℝ] minusKer where
  toFun z:=⟨![z 0,z 1,z 2,-z 0,-z 1,-z 2,0],by rw [minusKer_iff]; simp⟩
  invFun z := ![z.val 0,z.val 1,z.val 2]
  left_inv z := by funext i;fin_cases i <;> rfl
  right_inv z := by
    apply Subtype.ext
    have ⟨h0,h1,h2,h6⟩:=(minusKer_iff z.val).mp z.property
    funext i
    fin_cases i <;> simp [h0,h1,h2,h6]
  map_add' x y := by apply Subtype.ext;funext i;fin_cases i <;> simp [Pi.add_apply,add_comm]
  map_smul' r x := by apply Subtype.ext;funext i;fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul]

theorem plusMultiplicity_example : plusMultiplicity exampleSigma=4 := by
  have H:Module.finrank ℝ plusKer=4 := by
    rw [←plusEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hr:=LinearMap.finrank_range_add_finrank_ker (sigmaReal-1).mulVecLin
  rw [←Matrix.rank,H,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  unfold plusMultiplicity
  change 7-(sigmaReal-1).rank=4
  omega

theorem minusMultiplicity_example : minusMultiplicity exampleSigma=3 := by
  have H:Module.finrank ℝ minusKer=3 := by
    rw [←minusEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hr:=LinearMap.finrank_range_add_finrank_ker (sigmaReal+1).mulVecLin
  rw [←Matrix.rank,H,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  unfold minusMultiplicity
  change 7-(sigmaReal+1).rank=3
  omega

end
end ClarkeDilates
