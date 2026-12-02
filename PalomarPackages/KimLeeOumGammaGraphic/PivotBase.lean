module
public import PrincipalBound
public import Mathlib.Tactic.Ring
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {K E:Type*}[Field K][Fintype E][DecidableEq E]

def pivotInput (A:Matrix E E K)(X:Finset E) : Matrix E E K :=
  fun i j=>if i∈X then A i j else (1:Matrix E E K) i j

def pivotOutput (A:Matrix E E K)(X:Finset E)(σ:K) : Matrix E E K :=
  fun i j=>if i∈X then -σ*(1:Matrix E E K) i j else A i j

def pivot (A:Matrix E E K)(X:Finset E)(σ:K) : Matrix E E K :=
  pivotOutput A X σ * (pivotInput A X)⁻¹

theorem pivotInput_mulVec (A:Matrix E E K)(X:Finset E)(x:E→K)(i:E):
    (pivotInput A X*ᵥx) i=if i∈X then (A*ᵥx) i else x i := by
  by_cases hi:i∈X
  · simp [pivotInput,Matrix.mulVec,dotProduct,hi]
  · have he := congrFun (Matrix.one_mulVec x) i
    simpa [pivotInput,Matrix.mulVec,dotProduct,hi] using he

theorem pivotOutput_mulVec (A:Matrix E E K)(X:Finset E)(σ:K)(x:E→K)(i:E):
    (pivotOutput A X σ*ᵥx) i=if i∈X then -σ*x i else (A*ᵥx) i := by
  by_cases hi:i∈X
  · have he := congrFun (Matrix.one_mulVec x) i
    change (∑j:E,(1:Matrix E E K) i j*x j)=x i at he
    simp only [hi,ite_true,pivotOutput,Matrix.mulVec,dotProduct]
    rw [←he,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc]
  · simp [pivotOutput,Matrix.mulVec,dotProduct,hi]

theorem pivotInput_det_ne (A:Matrix E E K)(X:Finset E)(h:(principal A X).det≠0):
    (pivotInput A X).det≠0 := by
  apply isUnit_iff_ne_zero.mp
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have hz : (pivotInput A X)*ᵥ (x-y)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  have hs:supports (x-y) X := by
    intro i hi
    have hi' := congrFun hz i
    rw [pivotInput_mulVec,ite_eq_right hi] at hi'
    exact hi'
  have hker:∀i∈X,(A*ᵥ(x-y)) i=0 := by
    intro i hi
    have hi' := congrFun hz i
    rw [pivotInput_mulVec,ite_eq_left hi] at hi'
    exact hi'
  exact sub_eq_zero.mp ((principal_nonzero_iff A X).mp h _ hs hker)

theorem pivot_mulVec_input (A:Matrix E E K)(X:Finset E)(σ:K)(h:(principal A X).det≠0)
    (x:E→K) : pivot A X σ*ᵥ (pivotInput A X*ᵥx)=pivotOutput A X σ*ᵥx := by
  unfold pivot
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pivotInput_det_ne A X h)),Matrix.mul_one]

theorem pivot_product_entry (A:Matrix E E K)(X:Finset E)(σ:K)(i j:E):
    ((pivotInput A X)ᵀ*pivotOutput A X σ) i j=
      (if i∈X then 0 else A i j)+(if j∈X then -σ*A j i else 0) := by
  classical
  rw [Matrix.mul_apply,←Finset.sum_filter_add_sum_filter_not (s:=univ) (p:=fun k:E=>k∈X)]
  have h1 : (∑k∈univ.filter (fun k:E=>k∈X),(pivotInput A X)ᵀ i k*pivotOutput A X σ k j)
       =(if j∈X then -σ*A j i else 0) := by
    have he : (∑k∈univ.filter (fun k:E=>k∈X),(pivotInput A X)ᵀ i k*pivotOutput A X σ k j)
        =∑k∈univ.filter (fun k:E=>k∈X),if k=j then -σ*A k i else 0 := by
      apply sum_congr rfl
      intro k hk
      have hmem := (mem_filter.mp hk).2
      simp only [Matrix.transpose_apply,pivotInput,pivotOutput,hmem,ite_true]
      by_cases hkj:k=j
      · subst k; simp [mul_comm]
      · simp [hkj]
    rw [he]
    simp
  have h2 : (∑k∈univ.filter (fun k:E=>k∉X),(pivotInput A X)ᵀ i k*pivotOutput A X σ k j)
       =(if i∈X then 0 else A i j) := by
    have he : (∑k∈univ.filter (fun k:E=>k∉X),(pivotInput A X)ᵀ i k*pivotOutput A X σ k j)
        =∑k∈univ.filter (fun k:E=>k∉X),if k=i then A k j else 0 := by
      apply sum_congr rfl
      intro k hk
      have hmem := (mem_filter.mp hk).2
      simp only [Matrix.transpose_apply,pivotInput,pivotOutput,hmem,ite_false]
      by_cases hki:k=i
      · subst k; simp
      · simp [hki]
    rw [he]
    simp
  rw [h1,h2,add_comm]

theorem pivot_product_signed (A:Matrix E E K)(X:Finset E){σ:K}(hσ:σ*σ=1)
    (ht:Aᵀ=σ•A):((pivotInput A X)ᵀ*pivotOutput A X σ)ᵀ=
       σ•((pivotInput A X)ᵀ*pivotOutput A X σ) := by
  ext i j
  change ((pivotInput A X)ᵀ*pivotOutput A X σ) j i=σ*((pivotInput A X)ᵀ*pivotOutput A X σ) i j
  rw [pivot_product_entry,pivot_product_entry]
  have hji : A j i=σ*A i j := congrFun (congrFun ht i) j
  have hfactor : (σ-1)*(σ+1)=0 := by
    calc
      _=σ*σ-1:=by ring
      _=0:=by rw [hσ,sub_self]
  rcases mul_eq_zero.mp hfactor with h|h
  · have he : σ=1 := sub_eq_zero.mp h
    subst σ
    by_cases hi:i∈X <;> by_cases hj:j∈X <;> simp [hi,hj,hji]
  · have he : σ= -1 := eq_neg_of_add_eq_zero_left h
    subst σ
    by_cases hi:i∈X <;> by_cases hj:j∈X <;> simp [hi,hj,hji]

theorem pivot_signed (A:Matrix E E K)(X:Finset E){σ:K}(hσ:σ*σ=1)
    (ht:Aᵀ=σ•A)(h:(principal A X).det≠0) : signedSymmetric (pivot A X σ) := by
  let D:=pivotInput A X
  let C:=pivotOutput A X σ
  let W:=Dᵀ*C
  have hW : Wᵀ=σ•W:=pivot_product_signed A X hσ ht
  have hD:D.det≠0:=pivotInput_det_ne A X h
  have hInv : (D⁻¹)ᵀ*Dᵀ=1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),Matrix.transpose_one]
  have hB:pivot A X σ=(D⁻¹)ᵀ*W*D⁻¹ := by
    change C*D⁻¹=(D⁻¹)ᵀ*(Dᵀ*C)*D⁻¹
    rw [←Matrix.mul_assoc,hInv,Matrix.one_mul]
  refine ⟨σ,hσ,?_⟩
  rw [hB,Matrix.transpose_mul,Matrix.transpose_mul,hW,Matrix.transpose_transpose,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  simp [W,Matrix.mul_assoc]

#print axioms pivot_signed
end
end GammaDelta
