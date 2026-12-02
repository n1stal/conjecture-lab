module
public import PivotBase
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {K E:Type*}[hK:Field K][hFE:Fintype E][hDE:DecidableEq E]

/-- Twist of the feasible family uses symmetric difference of edge sets. -/
def symDiff (S X:Finset E):Finset E := (S\X)∪(X\S)

theorem mem_symDiff {S X:Finset E}{i:E} :
    i∈symDiff S X ↔ (i∈S∧i∉X)∨(i∈X∧i∉S) := by simp [symDiff]

theorem pivot_principal_singular_iff (A:Matrix E E K)(X S:Finset E){σ:K}
    (hσ:σ*σ=1)(hX:(principal A X).det≠0) :
    (principal (pivot A X σ) S).det=0 ↔ (principal A (symDiff S X)).det=0 := by
  classical
  have hD: (pivotInput A X).det≠0 := pivotInput_det_ne A X hX
  have hDi: Function.Injective (pivotInput A X).mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))
  have hσ0:σ≠0 := by intro h;rw [h,zero_mul] at hσ;exact zero_ne_one hσ
  rw [principal_singular_iff,principal_singular_iff]
  constructor
  · rintro ⟨z,hz,hzs,hzk⟩
    let x:E→K:=(pivotInput A X)⁻¹*ᵥz
    have hDx : pivotInput A X*ᵥx=z := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),Matrix.one_mulVec]
    have hCx : pivot A X σ*ᵥz=pivotOutput A X σ*ᵥx := by
      rw [←hDx,pivot_mulVec_input A X σ hX]
    have hx:x≠0 := by
      intro he
      apply hz
      rw [he,Matrix.mulVec_zero] at hDx
      exact hDx.symm
    refine ⟨x,hx,?_,?_⟩
    · intro i hi
      rw [mem_symDiff] at hi
      by_cases hXi:i∈X
      · have hSi:i∈S := by tauto
        have hk := hzk i hSi
        rw [hCx,pivotOutput_mulVec,ite_eq_left hXi] at hk
        exact (mul_eq_zero.mp hk).resolve_left (neg_ne_zero.mpr hσ0)
      · have hSi:i∉S := by tauto
        have hk := congrFun hDx i
        rw [pivotInput_mulVec,ite_eq_right hXi,hzs i hSi] at hk
        exact hk
    · intro i hi
      rcases mem_symDiff.mp hi with ⟨hSi,hXi⟩|⟨hXi,hSi⟩
      · have hk:=hzk i hSi
        rw [hCx,pivotOutput_mulVec,ite_eq_right hXi] at hk
        exact hk
      · have hk:=congrFun hDx i
        rw [pivotInput_mulVec,ite_eq_left hXi,hzs i hSi] at hk
        exact hk
  · rintro ⟨x,hx,hxs,hxk⟩
    let z:E→K:=pivotInput A X*ᵥx
    have hz:z≠0 := by
      intro h
      apply hx
      apply hDi
      exact h.trans (Matrix.mulVec_zero _).symm
    have hCx : pivot A X σ*ᵥz=pivotOutput A X σ*ᵥx := pivot_mulVec_input A X σ hX x
    refine ⟨z,hz,?_,?_⟩
    · intro i hSi
      change (pivotInput A X*ᵥx) i=0
      rw [pivotInput_mulVec]
      by_cases hXi:i∈X
      · rw [ite_eq_left hXi]
        exact hxk i (mem_symDiff.mpr (Or.inr ⟨hXi,hSi⟩))
      · rw [ite_eq_right hXi]
        apply hxs i
        rw [mem_symDiff]
        tauto
    · intro i hSi
      rw [hCx,pivotOutput_mulVec]
      by_cases hXi:i∈X
      · rw [ite_eq_left hXi]
        have hx0 : x i=0 := by
          apply hxs i
          rw [mem_symDiff]
          tauto
        rw [hx0,mul_zero]
      · rw [ite_eq_right hXi]
        exact hxk i (mem_symDiff.mpr (Or.inl ⟨hSi,hXi⟩))

universe uK uE
/-- Literal source representation: a symmetric or skew-symmetric matrix,
followed by an arbitrary feasible-set twist. -/
def Represented (K:Type uK) (E:Type uE)[hK:Field K][_hFE:Fintype E][hDE:DecidableEq E](P:Finset E→Prop):Prop :=
  ∃ A:Matrix E E K,∃X:Finset E,
    (Aᵀ=A∨Aᵀ= -A) ∧ ∀ S:Finset E,P S↔(principal A (symDiff S X)).det≠0

theorem represented_normal {P:Finset E→Prop}(h:Represented K E P)(he:P ∅):
    ∃B:Matrix E E K,signedSymmetric B∧∀S:Finset E,P S↔(principal B S).det≠0 := by
  obtain ⟨A,X,hs,hP⟩:=h
  have hX:(principal A X).det≠0 := by
    have hh: symDiff (∅:Finset E) X=X := by simp [symDiff]
    rw [←hh]
    exact (hP ∅).mp he
  obtain ⟨σ,hσ,ht⟩:signedSymmetric A := by
    rcases hs with h|h
    · exact ⟨1,one_mul _,by simpa using h⟩
    · exact ⟨-1,by simp,by simpa using h⟩
  refine ⟨pivot A X σ,pivot_signed A X hσ ht hX,?_⟩
  intro S
  rw [hP S,ne_eq,ne_eq,pivot_principal_singular_iff A X S hσ hX]

#print axioms represented_normal
end
end GammaDelta
