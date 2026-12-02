module
public import HeavyClassCount
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

theorem min_core_basis_bound (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E)):
    (min (basisCore M B).card (outsideCore M B).card)^2≤4*baseCount M := by
  let C:=outsideCore M B
  let r:=(basisCore M B).card
  let c:=C.card
  change (min r c)^2≤4*baseCount M
  by_cases hs:∀e∈C,2*(classSlice M C e).card≤C.card
  · exact (Nat.pow_le_pow_left (min_le_right r c) _).trans (low_class_bound M B C hB Subset.rfl hs)
  · push Not at hs
    obtain ⟨e,he,hl⟩:=hs
    have h:=heavy_class_bound M B C hB Subset.rfl he
    change r*(classSlice M C e).card≤baseCount M at h
    change c<2*(classSlice M C e).card at hl
    have hrc:=Nat.mul_le_mul_left r hl.le
    have heq:r*(2*(classSlice M C e).card)=2*(r*(classSlice M C e).card):=by ring
    rw [heq] at hrc
    have hmin:(min r c)*(min r c)≤ r*c:=Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    rw [pow_two]
    omega

theorem one_side_classes_bound (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    (hr:(basisCore M B).card^2≤4*baseCount M):
    (coreClasses M).card^2≤16*baseCount M := by
  let r:=(basisCore M B).card
  let d:=((outsideCore M B).image (classOf M)).card
  let m:=(coreClasses M).card
  have hmd:m≤ r+d:=core_card_le M B
  have hd:d^2≤4*baseCount M:=class_pair_bound M B (outsideCore M B) hB Subset.rfl
  change r^2≤4*baseCount M at hr
  change m^2≤16*baseCount M
  have hh:m^2≤(r+d)^2:=Nat.pow_le_pow_left hmd _
  calc
    m^2≤(r+d)^2:=hh
    _=r^2+d^2+2*r*d:=by ring
    _≤16*baseCount M:=by
      have hAM:=two_mul_le_add_sq r d
      omega

theorem basis_count_bound (M:Matroid E)(hM:M.E=Set.univ):
    (min (coreClasses M).card (coreClasses M✶).card)^2≤16*baseCount M := by
  obtain ⟨B,hB⟩:=exists_finset_base M
  have hmin:=min_core_basis_bound M B hB
  by_cases hr:(basisCore M B).card≤(outsideCore M B).card
  · rw [min_eq_left hr] at hmin
    exact (Nat.pow_le_pow_left (min_le_left _ _) _).trans (one_side_classes_bound M B hB hmin)
  · have hc:(outsideCore M B).card≤(basisCore M B).card:=by omega
    rw [min_eq_right hc] at hmin
    have hBd:M✶.IsBase (↑(univ\B):Set E):=by rw [coe_sdiff,coe_univ,←hM];exact hB.compl_isBase_dual
    have hCd:(basisCore M✶ (univ\B)).card^2≤4*baseCount M✶:=by
      rw [basisCore_dual_compl,baseCount_dual M hM];exact hmin
    have hh:=one_side_classes_bound M✶ (univ\B) hBd hCd
    rw [baseCount_dual M hM] at hh
    exact (Nat.pow_le_pow_left (min_le_right _ _) _).trans hh

#print axioms basis_count_bound
end
end GenusTutteStep
