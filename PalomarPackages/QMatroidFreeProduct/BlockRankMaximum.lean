module
public import BlockRank
@[expose] public section
noncomputable section
open Module Submodule LinearMap
namespace QFree
set_option linter.unusedSectionVars false

theorem exists_max_rank {K P Q : Type*} [Field K]
    [AddCommGroup P] [Module K P] [Module.Finite K P]
    [AddCommGroup Q] [Module K Q] [Module.Finite K Q] :
    ∃ L : P →ₗ[K] Q, finrank K L.range = min (finrank K P) (finrank K Q) := by
  by_cases h : finrank K P ≤ finrank K Q
  · obtain ⟨L,hL⟩ := finrank_le_iff_exists_linearMap.mp h
    exact ⟨L, (LinearEquiv.ofInjective L hL).finrank_eq.symm.trans (min_eq_left h).symm⟩
  · have h' : finrank K Q ≤ finrank K P := by omega
    obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp h'
    obtain ⟨L,hL⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have hs : Function.Surjective L := by
      intro q
      exact ⟨i q, LinearMap.congr_fun hL q⟩
    exact ⟨L, by rw [LinearMap.range_eq_top.mpr hs, finrank_top, min_eq_right h']⟩

variable {K U₁ U₂ R₁ R₂ E₂ : Type*} [Field K]
variable [AddCommGroup U₁] [Module K U₁] [Module.Finite K U₁]
variable [AddCommGroup U₂] [Module K U₂] [Module.Finite K U₂]
variable [AddCommGroup R₁] [Module K R₁] [Module.Finite K R₁]
variable [AddCommGroup R₂] [Module K R₂] [Module.Finite K R₂]
variable [AddCommGroup E₂] [Module K E₂]

theorem exists_residual_map (A : U₁ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂)
    (L : C.ker →ₗ[K] (R₁ ⧸ A.range)) :
    ∃ B : U₂ →ₗ[K] R₁, residualMap A B C = L := by
  obtain ⟨i, hi⟩ := A.range.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.range.mkQ_surjective)
  obtain ⟨j, hj⟩ := C.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨i.comp (L.comp j), ?_⟩
  ext x
  change A.range.mkQ (i (L (j x.val))) = L x
  have hx : j x.val = x := LinearMap.congr_fun hj x
  rw [hx]
  exact LinearMap.congr_fun hi (L x)

theorem block_rank_attains (A : U₁ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂) :
    ∃ B : U₂ →ₗ[K] R₁, finrank K (blockMap A B C).range =
      finrank K A.range + finrank K C.range +
      min (finrank K R₁ - finrank K A.range) (finrank K U₂ - finrank K C.range) := by
  obtain ⟨L,hL⟩ := exists_max_rank (K := K) (P := C.ker) (Q := R₁ ⧸ A.range)
  obtain ⟨B,hB⟩ := exists_residual_map A C L
  refine ⟨B,?_⟩
  rw [block_rank_formula, hB, hL, min_comm]
  have ha := A.range.finrank_quotient_add_finrank
  have hc := C.finrank_range_add_finrank_ker
  have h₁ : finrank K (R₁ ⧸ A.range) = finrank K R₁ - finrank K A.range := by omega
  have h₂ : finrank K C.ker = finrank K U₂ - finrank K C.range := by omega
  rw [h₁,h₂]

theorem block_rank_attains_offset (A : U₁ →ₗ[K] R₁) (C : U₂ →ₗ[K] R₂)
    (D : U₂ →ₗ[K] R₁) (i : U₂ →ₗ[K] E₂) (hi : Function.Injective i) :
    ∃ T : E₂ →ₗ[K] R₁, finrank K (blockMap A (D + T.comp i) C).range =
      finrank K A.range + finrank K C.range +
      min (finrank K R₁ - finrank K A.range) (finrank K U₂ - finrank K C.range) := by
  obtain ⟨B,hB⟩ := block_rank_attains A C
  obtain ⟨j,hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(B-D).comp j, ?_⟩
  have h : D + (((B-D).comp j).comp i) = B := by
    rw [LinearMap.comp_assoc, hj, LinearMap.comp_id]
    abel
  rw [h,hB]

#print axioms block_rank_attains_offset
end QFree
