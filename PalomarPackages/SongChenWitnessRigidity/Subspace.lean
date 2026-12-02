module
public import Scope
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]


theorem localBob_one : localBob (1:Matrix α α ℂ)=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j <;> by_cases h' : a=b <;> simp [localBob,Matrix.one_apply,h,h']

theorem localBob_mul (U V : Matrix α α ℂ) : localBob U * localBob V=localBob (U*V) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.mul_apply,localBob,Fintype.sum_prod_type]
  by_cases h : i=j
  · subst j; simp [ite_mul,mul_ite]
  · simp [h,ite_mul,mul_ite]

theorem localBob_adj (U : Matrix α α ℂ) : (localBob U)ᴴ=localBob Uᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j; simp [localBob,Matrix.conjTranspose_apply]
  · simp [localBob,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem conjugate_swap (U : Matrix α α ℂ) (i j a b : α) :
    (localBob U*(tensorSwap (α:=α))*localBob Uᴴ) (i,a) (j,b)=U a j*conj (U b i) := by
  have he (k c : α) : (localBob U*(tensorSwap (α:=α))) (i,a) (k,c)=(if i=c then U a k else 0) := by
    simp [Matrix.mul_apply,localBob,tensorSwap,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type,he,localBob,Matrix.conjTranspose_apply,ite_mul,mul_ite]

theorem localAntisymProjection_conj (U : Matrix α α ℂ) (_hu : U*Uᴴ=1) :
    localAntisymProjection U=(1/2:ℂ) • (1-localBob U*(tensorSwap (α:=α))*localBob Uᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [localAntisymProjection,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,conjugate_swap,smul_eq_mul]
  ring

theorem localAntisymProjection_range (U : Matrix α α ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (v : α×α→ℂ) : localAntisymProjection U *ᵥ v=v ↔
    ∃ z : α×α→ℂ, tensorSwap *ᵥ z = -z ∧ v=localBob U *ᵥ z := by
  let V := localBob U
  let Vh := localBob Uᴴ
  have hV : Vh*V=1 := by rw [show Vh=localBob Uᴴ from rfl,show V=localBob U from rfl,localBob_mul,hu,localBob_one]
  have hV' : V*Vh=1 := by rw [show Vh=localBob Uᴴ from rfl,show V=localBob U from rfl,localBob_mul,hu',localBob_one]
  have hact : localAntisymProjection U *ᵥ v=v ↔ (V*tensorSwap*Vh) *ᵥ v=-v := by
    rw [localAntisymProjection_conj U hu']
    change ((1/2:ℂ) • (1-V*tensorSwap*Vh)) *ᵥ v=v ↔ _
    rw [Matrix.smul_mulVec,sub_mulVec,one_mulVec]
    constructor
    · intro h; funext p; have e := congrFun h p; simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply] at e ⊢; linear_combination -2*e
    · intro h; rw [h]; funext p; simp [Pi.smul_apply,smul_eq_mul]; ring
  rw [hact]
  constructor
  · intro h
    refine ⟨Vh *ᵥ v,?_,?_⟩
    · have he := congrArg (fun w => Vh *ᵥ w) h
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Vh (V*tensorSwap) Vh, ← Matrix.mul_assoc Vh V tensorSwap, hV, one_mul, ← Matrix.mulVec_mulVec] at he
      simpa [Matrix.mulVec_neg] using he
    · rw [Matrix.mulVec_mulVec,hV',one_mulVec]
  · rintro ⟨z,hz,hv⟩
    change v=V *ᵥ z at hv
    have he : Vh *ᵥ (V *ᵥ z) = z := by rw [Matrix.mulVec_mulVec,hV,one_mulVec]
    rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he,hz,Matrix.mulVec_neg]

/-- Literal subspace version of Song–Chen Conjecture 13: every vector in the
projector's range is exactly a Bob-unitary transform of an antisymmetric tensor,
and conversely. -/
theorem conjecture13_subspace (m : ℕ) (P : Matrix (Fin m×Fin m) (Fin m×Fin m) ℂ)
    (hh : P.IsHermitian) (hid : P*P=P) (hr : 2*P.rank=m*(m-1))
    (hs : UnitSchmidtBound P) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      ∀ v : Fin m×Fin m→ℂ, P *ᵥ v=v ↔
        ∃ z : Fin m×Fin m→ℂ, tensorSwap *ᵥ z=-z ∧ v=localBob U *ᵥ z := by
  obtain ⟨U,hu,hu',he⟩ := conjecture13_rank m P hh hid hr hs
  refine ⟨U,hu,hu',fun v => ?_⟩
  rw [he]
  exact localAntisymProjection_range U hu hu' v

#print axioms conjecture13_subspace
end
end SongChen
