module

public import BorgProof.BorgCrossDefinitions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Source-only actual hereditary tensor construction.  The two copies occupy
disjoint tagged coordinate sets, rather than abstract cardinality surrogates. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace BorgCross
open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α] [Fintype α]

def leftEmbedding : α ↪ Sum α α := ⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
def rightEmbedding : α ↪ Sum α α := ⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩

def joinRows (A B : Finset α) : Finset (Sum α α) :=
  A.map leftEmbedding ∪ B.map rightEmbedding

def leftPart (X : Finset (Sum α α)) : Finset α :=
  univ.filter (fun x=>Sum.inl x∈X)

def rightPart (X : Finset (Sum α α)) : Finset α :=
  univ.filter (fun x=>Sum.inr x∈X)

@[simp] theorem inl_mem_join {A B : Finset α} {x : α} :
    Sum.inl x∈joinRows A B ↔ x∈A := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with ha|hb
    · obtain ⟨a,ham,he⟩:=Finset.mem_map.mp ha
      change Sum.inl a=Sum.inl x at he
      exact (Sum.inl.inj he) ▸ ham
    · obtain ⟨b,_,he⟩:=Finset.mem_map.mp hb
      change Sum.inr b=Sum.inl x at he
      cases he
  · intro hx
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)

@[simp] theorem inr_mem_join {A B : Finset α} {x : α} :
    Sum.inr x∈joinRows A B ↔ x∈B := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with ha|hb
    · obtain ⟨a,_,he⟩:=Finset.mem_map.mp ha
      change Sum.inl a=Sum.inr x at he
      cases he
    · obtain ⟨b,hbm,he⟩:=Finset.mem_map.mp hb
      change Sum.inr b=Sum.inr x at he
      exact (Sum.inr.inj he) ▸ hbm
  · intro hx
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)

@[simp] theorem mem_leftPart {X:Finset (Sum α α)} {x:α} :
    x∈leftPart X ↔ Sum.inl x∈X := by simp [leftPart]

@[simp] theorem mem_rightPart {X:Finset (Sum α α)} {x:α} :
    x∈rightPart X ↔ Sum.inr x∈X := by simp [rightPart]

@[simp] theorem left_join (A B : Finset α) : leftPart (joinRows A B)=A := by
  ext x
  simp

@[simp] theorem right_join (A B : Finset α) : rightPart (joinRows A B)=B := by
  ext x
  simp

@[simp] theorem join_parts (X : Finset (Sum α α)) :
    joinRows (leftPart X) (rightPart X)=X := by
  ext x
  cases x <;> simp

theorem join_injective : Function.Injective (fun p:Finset α×Finset α=>joinRows p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · simpa only [left_join] using congrArg leftPart h
  · simpa only [right_join] using congrArg rightPart h

def tensor (D E : Family α) : Family (Sum α α) :=
  (D.product E).image (fun p=>joinRows p.1 p.2)

@[simp] theorem mem_tensor {D E : Family α} {X:Finset (Sum α α)} :
    X∈tensor D E ↔ leftPart X∈D ∧ rightPart X∈E := by
  unfold tensor
  constructor
  · intro h
    obtain ⟨⟨A,B⟩,hp,rfl⟩:=Finset.mem_image.mp h
    simpa only [left_join,right_join] using Finset.mem_product.mp hp
  · rintro ⟨hA,hB⟩
    exact Finset.mem_image.mpr ⟨(leftPart X,rightPart X),Finset.mem_product.mpr ⟨hA,hB⟩,join_parts X⟩

theorem tensor_card (D E : Family α) : (tensor D E).card=D.card*E.card := by
  unfold tensor
  rw [Finset.card_image_of_injOn join_injective.injOn]
  exact Finset.card_product D E

theorem tensor_hereditary {D E : Family α} (hD:Hereditary D) (hE:Hereditary E) :
    Hereditary (tensor D E) := by
  intro X Y hX hY
  obtain ⟨hXd,hXe⟩:=mem_tensor.mp hX
  exact mem_tensor.mpr ⟨hD hXd (fun x hx=>mem_leftPart.mpr (hY (mem_leftPart.mp hx))),
    hE hXe (fun x hx=>mem_rightPart.mpr (hY (mem_rightPart.mp hx)))⟩

theorem tensor_mono {A B C D : Family α} (hA:A⊆C) (hB:B⊆D) :
    tensor A B⊆tensor C D := by
  intro X hX
  obtain ⟨ha,hb⟩:=mem_tensor.mp hX
  exact mem_tensor.mpr ⟨hA ha,hB hb⟩

theorem cross_symm {A B : Family α} (h:Cross A B) : Cross B A := by
  intro X hX Y hY
  simpa only [Finset.inter_comm] using h Y hY X hX

theorem cross_tensor_left {A B C D : Family α} (h:Cross A C) :
    Cross (tensor A B) (tensor C D) := by
  intro X hX Y hY
  obtain ⟨x,hx⟩:=h _ (mem_tensor.mp hX).1 _ (mem_tensor.mp hY).1
  obtain ⟨hXL,hYL⟩:=Finset.mem_inter.mp hx
  exact ⟨Sum.inl x,Finset.mem_inter.mpr ⟨mem_leftPart.mp hXL,mem_leftPart.mp hYL⟩⟩

theorem cross_tensor_right {A B C D : Family α} (h:Cross B D) :
    Cross (tensor A B) (tensor C D) := by
  intro X hX Y hY
  obtain ⟨x,hx⟩:=h _ (mem_tensor.mp hX).2 _ (mem_tensor.mp hY).2
  obtain ⟨hXR,hYR⟩:=Finset.mem_inter.mp hx
  exact ⟨Sum.inr x,Finset.mem_inter.mpr ⟨mem_rightPart.mp hXR,mem_rightPart.mp hYR⟩⟩

theorem star_tensor_left (D E : Family α) (x:α) :
    star (tensor D E) (Sum.inl x)=tensor (star D x) E := by
  ext X
  simp only [star,Finset.mem_filter,mem_tensor,mem_leftPart]
  tauto

theorem star_tensor_right (D E : Family α) (x:α) :
    star (tensor D E) (Sum.inr x)=tensor D (star E x) := by
  ext X
  simp only [star,Finset.mem_filter,mem_tensor,mem_rightPart]
  tauto

theorem M_le_card (D:Family α) : M D≤D.card := by
  unfold M
  apply Finset.sup_le_iff.mpr
  intro x _
  exact Finset.card_le_card (star_subset D x)

theorem M_tensor_self_le (D:Family α) :
    M (tensor D D)≤M D*D.card := by
  unfold M
  apply Finset.sup_le_iff.mpr
  intro z _
  cases z with
  | inl x =>
    rw [star_tensor_left,tensor_card]
    exact Nat.mul_le_mul_right _ (star_card_le D x)
  | inr x =>
    rw [star_tensor_right,tensor_card,Nat.mul_comm D.card]
    exact Nat.mul_le_mul_right _ (star_card_le D x)

theorem exists_largest_star (D:Family α) (hne:Nonempty α) :
    ∃ x:α,(star D x).card=M D := by
  obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset α)
    (fun x=>(star D x).card) (by obtain ⟨x⟩:=hne; exact ⟨x,Finset.mem_univ _⟩)
  refine ⟨x,le_antisymm (star_card_le D x) ?_⟩
  unfold M
  exact Finset.sup_le_iff.mpr hmax

#print axioms tensor_hereditary
#print axioms M_tensor_self_le
end BorgCross
