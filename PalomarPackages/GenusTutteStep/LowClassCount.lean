module
public import PairCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

def classSlice (M:Matroid E)(C:Finset E)(e:E):Finset E :=
  C.filter (fun f=>classOf M e=classOf M f)

def otherSlice (M:Matroid E)(C:Finset E)(e:E):Finset E :=
  C.filter (fun f=>classOf M e≠classOf M f)

@[simp] lemma mem_classSlice {M:Matroid E}{C:Finset E}{e f:E}:
    f∈classSlice M C e↔f∈C∧classOf M e=classOf M f:=by simp [classSlice]

@[simp] lemma mem_otherSlice {M:Matroid E}{C:Finset E}{e f:E}:
    f∈otherSlice M C e↔f∈C∧classOf M e≠classOf M f:=by simp [otherSlice]

lemma slice_card_add (M:Matroid E)(C:Finset E)(e:E):
    (classSlice M C e).card+(otherSlice M C e).card=C.card:=by
  exact card_filter_add_card_filter_not (fun f=>classOf M e=classOf M f)

def pairSigma (M:Matroid E)(C:Finset E):
    CorePairs M C ≃ Σ e:↥C, ↥(otherSlice M C e.val) where
  toFun p:=⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,mem_otherSlice.mpr p.property.2⟩⟩
  invFun p:=⟨(p.1.val,p.2.val),p.1.property,mem_otherSlice.mp p.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem pairs_card_eq (M:Matroid E)(C:Finset E):
    Nat.card (CorePairs M C)=∑ e:↥C,(otherSlice M C e.val).card := by
  rw [Nat.card_congr (pairSigma M C)]
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply sum_congr rfl
  intro e _
  exact Fintype.card_coe _

theorem low_class_bound (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B)(hSmall:∀e∈C,2*(classSlice M C e).card≤C.card):
    C.card^2≤4*baseCount M := by
  have hsum:(∑ _e:↥C,C.card)≤∑ e:↥C, 2*(otherSlice M C e.val).card:=by
    apply sum_le_sum
    intro e _
    have hs:=hSmall e.val e.property
    have ht:=slice_card_add M C e.val
    omega
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hsum
  rw [←mul_sum,←pairs_card_eq] at hsum
  change C.card*C.card≤2*Nat.card (CorePairs M C) at hsum
  have hpair:=pair_count_bound M B C hB hC
  rw [pow_two]
  omega

#print axioms low_class_bound
end
end GenusTutteStep
