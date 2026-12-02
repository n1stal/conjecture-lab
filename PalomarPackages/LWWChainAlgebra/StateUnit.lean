module
public import StateProduct
@[expose] public section
namespace LWWAlgebra
open Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def unitRaw (M:Matroid E)(U:Finset E)(m:ℕ):RawState E m :=
  (fun i=>if i=Fin.last m then U else cl M ∅,fun _=>∅,∅)

theorem unit_valid (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool)
    (h:odd=false∨flat M ∅):Valid M U m odd (unitRaw M U m) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i; unfold unitRaw; dsimp only
    split
    · exact hU
    · exact cl_idempotent _ _
  · intro i j hij
    change (if i=Fin.last m then U else cl M ∅)⊆(if j=Fin.last m then U else cl M ∅)
    by_cases hi:i=Fin.last m
    · have hj:j=Fin.last m:=le_antisymm (Fin.le_last _) (hi ▸ hij)
      simp [hi,hj]
    · by_cases hj:j=Fin.last m
      · simpa [hi,hj] using bottom_subset_flat M hU
      · simp [hi,hj]
  · simp [unitRaw]
  · intro i
    apply good_empty_flat
    change flat M (if i.castSucc=Fin.last m then U else cl M ∅)
    rw [ite_eq_right (Fin.castSucc_ne_last i)]
    exact cl_idempotent _ _
  · cases odd
    · rfl
    · have hlo:flat M ∅:=h.resolve_left (by decide)
      exact good_empty_flat M ∅ _ hlo

theorem state_nonempty_unit_condition (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)
    (a:State M U m odd):odd=false∨flat M ∅ := by
  cases odd
  · exact Or.inl rfl
  · apply Or.inr
    by_contra hn
    have hne:(cl M (∅:Finset E)).Nonempty:=by
      by_contra h; exact hn (not_nonempty_iff_eq_empty.mp h)
    obtain ⟨e,he⟩:=hne
    have hsub:cl M ∅⊆a.val.1 0:=bottom_subset_flat M (valid_flat M a.property 0)
    have hg:=valid_odd M a.property
    exact hg.2 e (mem_sdiff.mpr ⟨hsub he,by simp⟩) (cl_mono M (empty_subset _) he)

theorem unit_raw_merge (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U m odd):
    rawMerge M (unitRaw M U m) a.val=a.val := by
  apply Prod.ext
  · funext i
    change join M (if i=Fin.last m then U else cl M ∅) (a.val.1 i)=a.val.1 i
    by_cases hi:i=Fin.last m
    · rw [ite_eq_left hi,hi,valid_top M a.property,join_self_flat M U (by rw [←valid_top M a.property]; exact valid_flat M a.property _)]
    · rw [ite_eq_right hi,join_unit M _ (valid_flat M a.property i)]
  · apply Prod.ext
    · funext i; exact empty_union _
    · exact empty_union _

theorem unit_mergeOK (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U m odd):
    MergeOK M U m odd (unitRaw M U m) a.val := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [unit_raw_merge M U m odd a]; exact a.property
  · intro i
    rw [unit_raw_merge M U m odd a]
    change _=rk M (if i.castSucc=Fin.last m then U else cl M ∅)+_
    rw [ite_eq_right (Fin.castSucc_ne_last i),rk_cl,rk_empty,zero_add]
  · intro i; exact disjoint_empty_left _
  · exact disjoint_empty_left _

def optUnit (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool):Option (State M U m odd) :=
  if h:odd=false∨flat M ∅ then some ⟨unitRaw M U m,unit_valid M U hU m odd h⟩ else none

theorem optUnit_left (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool)(a:Option (State M U m odd)):
    optProduct M U m odd (optUnit M U hU m odd) a=a := by
  cases a with
  | none => unfold optUnit; split <;> rfl
  | some a =>
    unfold optUnit
    rw [dite_eq_left (state_nonempty_unit_condition M U m odd a)]
    simp only [optProduct,stateProduct]
    rw [dite_eq_left (unit_mergeOK M U m odd a)]
    congr 1
    exact Subtype.ext (unit_raw_merge M U m odd a)

def ChainMonoid (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(_hG:M.E=Set.univ)(_hU:flat M U) :=
  Option (State M U m odd)

instance chainMonoidFintype (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U) :
    Fintype (ChainMonoid M U m odd hG hU) := inferInstanceAs (Fintype (Option (State M U m odd)))

instance chainMonoidStructure (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U) :
    CommMonoidWithZero (ChainMonoid M U m odd hG hU) where
  mul := optProduct M U m odd
  one := optUnit M U hU m odd
  zero := none
  mul_assoc := optProduct_assoc M hG U hU m odd
  mul_comm := optProduct_comm M U m odd
  one_mul := optUnit_left M U hU m odd
  mul_one a := by
    change Option (State M U m odd) at a
    change optProduct M U m odd a (optUnit M U hU m odd)=a
    rw [optProduct_comm, optUnit_left]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

#print axioms chainMonoidStructure
end
end LWWAlgebra
