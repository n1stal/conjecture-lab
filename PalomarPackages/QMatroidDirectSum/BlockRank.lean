module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
@[expose] public section
noncomputable section
open Module Submodule LinearMap
namespace QFree
set_option linter.unusedSectionVars false
variable {K U₁ U₂ R₁ R₂ : Type*} [Field K]
variable [AddCommGroup U₁] [Module K U₁] [Module.Finite K U₁]
variable [AddCommGroup U₂] [Module K U₂] [Module.Finite K U₂]
variable [AddCommGroup R₁] [Module K R₁] [Module.Finite K R₁]
variable [AddCommGroup R₂] [Module K R₂] [Module.Finite K R₂]

def blockMap (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    U₁ × U₂ →ₗ[K] R₁ × R₂ :=
  (A.coprod B).prod (C.comp (LinearMap.snd K U₁ U₂))

@[simp] theorem blockMap_apply (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂)
    (x : U₁ × U₂) : blockMap A B C x = (A x.1 + B x.2, C x.2) := rfl

def residualMap (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    C.ker →ₗ[K] (R₁ ⧸ A.range) :=
  A.range.mkQ.comp (B.domRestrict C.ker)

theorem ker_block_finrank (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    finrank K (blockMap A B C).ker = finrank K A.ker + finrank K (residualMap A B C).ker := by
  let W := (blockMap A B C).ker
  let D := residualMap A B C
  let p : W →ₗ[K] C.ker := (LinearMap.snd K U₁ U₂).domRestrict W |>.codRestrict C.ker (by
    intro x
    have hx := x.property
    change blockMap A B C x.val = 0 at hx
    rw [blockMap_apply] at hx
    exact congrArg Prod.snd hx)
  let f : W →ₗ[K] D.ker := p.codRestrict D.ker (by
    intro x
    change A.range.mkQ (B x.val.2) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    have hx := x.property
    change blockMap A B C x.val = 0 at hx
    rw [blockMap_apply] at hx
    have hx₁ : A x.val.1 + B x.val.2 = 0 := congrArg Prod.fst hx
    refine ⟨-x.val.1, ?_⟩
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left (by simpa [add_comm] using hx₁ : B x.val.2 + A x.val.1 = 0))
  have hf : Function.Surjective f := by
    intro y
    have hy := y.property
    change A.range.mkQ (B y.val.val) = 0 at hy
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hy
    obtain ⟨x, hx⟩ := hy
    have hC : C y.val.val = 0 := y.val.property
    refine ⟨⟨(-x, y.val.val), ?_⟩, ?_⟩
    · change blockMap A B C (-x, y.val.val) = 0
      rw [blockMap_apply, map_neg, hx, neg_add_cancel, hC]
      rfl
    · apply Subtype.ext
      apply Subtype.ext
      rfl
  have hrange : finrank K f.range = finrank K D.ker := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top]
  let g : A.ker →ₗ[K] f.ker := (((LinearMap.inl K U₁ U₂).comp A.ker.subtype).codRestrict W (by
    intro x
    change blockMap A B C (x.val, 0) = 0
    rw [blockMap_apply, map_zero, map_zero, add_zero]
    have hx : A x.val = 0 := x.property
    rw [hx]
    rfl)).codRestrict f.ker (by
      intro x
      change f _ = 0
      apply Subtype.ext
      apply Subtype.ext
      rfl)
  have hginj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : f.ker => z.val.val.1) h
  have hgsurj : Function.Surjective g := by
    intro x
    have hx : f x.val = 0 := x.property
    have hx₂ : x.val.val.2 = 0 := congrArg (fun z : D.ker => z.val.val) hx
    have hx₁ : A x.val.val.1 = 0 := by
      have h := x.val.property
      change blockMap A B C x.val.val = 0 at h
      rw [blockMap_apply, hx₂, map_zero, map_zero, add_zero] at h
      exact congrArg Prod.fst h
    refine ⟨⟨x.val.val.1, hx₁⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl hx₂.symm
  have hk : finrank K A.ker = finrank K f.ker := (LinearEquiv.ofBijective g ⟨hginj,hgsurj⟩).finrank_eq
  have := f.finrank_range_add_finrank_ker
  change finrank K f.range + finrank K f.ker = finrank K W at this
  rw [hrange, ← hk] at this
  exact this.symm.trans (Nat.add_comm _ _)

theorem block_rank_formula (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    finrank K (blockMap A B C).range = finrank K A.range + finrank K C.range +
      finrank K (residualMap A B C).range := by
  have h := (blockMap A B C).finrank_range_add_finrank_ker
  rw [ker_block_finrank, Module.finrank_prod] at h
  have ha := A.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  have hd := (residualMap A B C).finrank_range_add_finrank_ker
  omega

theorem block_rank_le (A : U₁ →ₗ[K] R₁) (B : U₂ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    finrank K (blockMap A B C).range ≤ finrank K A.range + finrank K C.range +
      min (finrank K R₁ - finrank K A.range) (finrank K U₂ - finrank K C.range) := by
  rw [block_rank_formula]
  apply Nat.add_le_add_left
  have ha := A.range.finrank_quotient_add_finrank
  have hc := C.finrank_range_add_finrank_ker
  have h₁ := (residualMap A B C).range.finrank_le
  have h₂ := (residualMap A B C).finrank_range_le
  exact le_min (by omega) (by omega)

#print axioms block_rank_le
end QFree
