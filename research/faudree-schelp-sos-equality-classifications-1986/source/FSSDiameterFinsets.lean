module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
namespace FSS1986
open Finset
open scoped BigOperators Classical FinsetFamily

namespace DiameterProof
set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

def Supported (S : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A ⊆ S

def TIntersect (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

def SDist (A B : Finset α) : ℕ := ((A \ B) ∪ (B \ A)).card

def SDiameter (s : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, SDist A B ≤ s

def LowBall (S : Finset α) (r : ℕ) : Finset (Finset α) :=
  S.powerset.filter fun A => A.card ≤ r

def TopBall (S : Finset α) (r : ℕ) : Finset (Finset α) :=
  S.powerset.filter fun A => S.card ≤ A.card+r

@[simp] theorem mem_lowBall {S A : Finset α} {r} :
    A ∈ LowBall S r ↔ A ⊆ S ∧ A.card≤r := by simp [LowBall]

@[simp] theorem mem_topBall {S A : Finset α} {r} :
    A ∈ TopBall S r ↔ A ⊆ S ∧ S.card≤A.card+r := by simp [TopBall]

theorem lowBall_supported (S : Finset α) (r : ℕ) : Supported S (LowBall S r) :=
  fun _A h => (mem_lowBall.mp h).1

theorem topBall_supported (S : Finset α) (r : ℕ) : Supported S (TopBall S r) :=
  fun _A h => (mem_topBall.mp h).1

theorem lowBall_card (S : Finset α) (r : ℕ) :
    (LowBall S r).card = ∑ i ∈ range (r+1),S.card.choose i := by
  classical
  have he : LowBall S r = (range (r+1)).biUnion (fun i => S.powersetCard i) := by
    ext A
    simp only [mem_lowBall,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · rintro ⟨hS,hr⟩
      exact ⟨A.card,by omega,hS,rfl⟩
    · rintro ⟨i,hi,hS,rfl⟩
      exact ⟨hS,by omega⟩
  rw [he,card_biUnion]
  · simp only [card_powersetCard]
  · intro i hi j hj hij
    exact disjoint_left.mpr fun A hA hB =>
      hij ((mem_powersetCard.mp hA).2.symm.trans (mem_powersetCard.mp hB).2)

theorem complement_twice {S A : Finset α} (hA : A ⊆ S) :
    S \ (S \ A)=A := by
  ext x
  constructor
  · intro hx
    have hh := mem_sdiff.mp hx
    by_contra hn
    exact hh.2 (mem_sdiff.mpr ⟨hh.1,hn⟩)
  · intro hx
    exact mem_sdiff.mpr ⟨hA hx,fun h => (mem_sdiff.mp h).2 hx⟩

theorem complement_inj {S : Finset α} {F : Finset (Finset α)}
    (hF:Supported S F) : Set.InjOn (fun A : Finset α => S \ A) F := by
  intro A hA B hB e
  have he:= congrArg (fun A : Finset α => S \ A) e
  rwa [complement_twice (hF A hA),complement_twice (hF B hB)] at he

theorem complement_card {S : Finset α} {F : Finset (Finset α)}
    (hF:Supported S F) : (F.image (fun A=>S \ A)).card=F.card :=
  card_image_of_injOn (complement_inj hF)

theorem complement_top_low (S : Finset α) (r : ℕ) :
    (TopBall S r).image (fun A=>S \ A)=LowBall S r := by
  ext A
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩:=mem_image.mp h
    have hS: B⊆S:=(mem_topBall.mp hB).1
    have hC := (mem_topBall.mp hB).2
    have hle := card_le_card hS
    exact mem_lowBall.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hS]; omega⟩
  · intro h
    have hS: A⊆S:=(mem_lowBall.mp h).1
    have hr: A.card≤r:=(mem_lowBall.mp h).2
    have hle:=card_le_card hS
    refine mem_image.mpr ⟨S\A,mem_topBall.mpr ⟨sdiff_subset,?_⟩,complement_twice hS⟩
    rw [card_sdiff_of_subset hS]
    omega

theorem top_low_card (S : Finset α) (r : ℕ) :
    (TopBall S r).card=(LowBall S r).card := by
  rw [←complement_top_low,complement_card (topBall_supported S r)]

theorem lowBall_zero (S : Finset α) : LowBall S 0={∅} := by
  ext A
  simp only [mem_lowBall,Nat.le_zero,card_eq_zero,mem_singleton]
  constructor
  · exact And.right
  · rintro rfl
    exact ⟨empty_subset _,rfl⟩

theorem topBall_zero (S : Finset α) : TopBall S 0={S} := by
  ext A
  simp only [mem_topBall,add_zero,mem_singleton]
  exact ⟨fun h=>eq_of_subset_of_card_le h.1 h.2,fun h=>by subst A; simp⟩

theorem slice_supported {S : Finset α} {F : Finset (Finset α)} (hF:Supported S F) (z:α) :
    Supported (S.erase z) (F.nonMemberSubfamily z) ∧
    Supported (S.erase z) (F.memberSubfamily z) := by
  constructor
  · intro A hA x hx
    have h:=mem_nonMemberSubfamily.mp hA
    exact mem_erase.mpr ⟨fun e=>h.2 (e ▸ hx),hF _ h.1 hx⟩
  · intro A hA x hx
    have h:=mem_memberSubfamily.mp hA
    exact mem_erase.mpr ⟨fun e=>h.2 (e ▸ hx),hF _ h.1 (mem_insert_of_mem hx)⟩

theorem topBall_slices {S : Finset α} {z : α} (hz:z∈S) (r:ℕ) :
    (TopBall S (r+1)).nonMemberSubfamily z=TopBall (S.erase z) r ∧
    (TopBall S (r+1)).memberSubfamily z=TopBall (S.erase z) (r+1) := by
  have hS:=card_erase_of_mem hz
  constructor
  · ext A
    simp only [mem_nonMemberSubfamily,mem_topBall,hS]
    constructor
    · rintro ⟨⟨hs,hc⟩,hna⟩
      have hp : 0<S.card:=card_pos.mpr ⟨z,hz⟩
      refine ⟨?_,by omega⟩
      intro x hx
      exact mem_erase.mpr ⟨fun e=>hna (e ▸ hx),hs hx⟩
    · rintro ⟨hs,hc⟩
      have hp : 0<S.card:=card_pos.mpr ⟨z,hz⟩
      exact ⟨⟨hs.trans (erase_subset _ _),by omega⟩,fun h=>(mem_erase.mp (hs h)).1 rfl⟩
  · ext A
    simp only [mem_memberSubfamily,mem_topBall,hS]
    constructor
    · rintro ⟨⟨hs,hc⟩,hna⟩
      rw [card_insert_of_notMem hna] at hc
      refine ⟨?_,by omega⟩
      intro x hx
      exact mem_erase.mpr ⟨fun e=>hna (e ▸ hx),hs (mem_insert_of_mem hx)⟩
    · rintro ⟨hs,hc⟩
      have hna : z∉A:=fun h=>(mem_erase.mp (hs h)).1 rfl
      have hsub : insert z A ⊆ S:=insert_subset hz (hs.trans (erase_subset _ _))
      exact ⟨⟨hsub,by rw [card_insert_of_notMem hna]; omega⟩,hna⟩

end DiameterProof
end FSS1986
