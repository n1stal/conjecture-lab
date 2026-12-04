module
public import HornSingleBalance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Elementary positive correlation for implication masks by component swapping.
No external correlation inequality, special graph theorem, or numeric premise. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HornSingle
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def diff (T V : Finset α) : Finset α := (T\V)∪(V\T)

def ClosedPart (edge : α→α→Prop) (D K : Finset α) : Prop :=
  K⊆D ∧ ∀ a∈K, ∀ b∈D, (edge a b ∨ edge b a) → b∈K

noncomputable def part (edge : α→α→Prop) (D : Finset α) (x : α) : Finset α := by
  classical exact D.filter (fun y => ∀ K : Finset α, x∈K → ClosedPart edge D K → y∈K)

theorem part_subset (edge : α→α→Prop) (D : Finset α) (x : α) :
    part edge D x⊆D := by
  classical exact filter_subset _ _

theorem root_part (edge : α→α→Prop) {D : Finset α} {x : α} (hx : x∈D) :
    x∈part edge D x := by
  classical
  unfold part
  exact mem_filter.mpr ⟨hx,fun _ h _ => h⟩

theorem part_min (edge : α→α→Prop) {D K : Finset α} {x : α}
    (hx : x∈K) (hK : ClosedPart edge D K) :
    part edge D x⊆K := by
  classical
  intro y hy
  exact (mem_filter.mp hy).2 K hx hK

theorem part_closed (edge : α→α→Prop) (D : Finset α) (x : α) :
    ClosedPart edge D (part edge D x) := by
  classical
  refine ⟨part_subset _ _ _,?_⟩
  intro a ha b hb he
  unfold part at ha ⊢
  exact mem_filter.mpr ⟨hb,fun K hx hK =>
    hK.2 a ((mem_filter.mp ha).2 K hx hK) b hb he⟩

theorem pure_sign {edge : α→α→Prop} {T V : Finset α}
    (hT : Obeys edge T) (hV : Obeys edge V) :
    ClosedPart edge (diff T V) (V\T) := by
  refine ⟨?_,?_⟩
  · intro a ha
    exact mem_union_right _ ha
  · intro a ha b hb hed
    have haV := (mem_sdiff.mp ha).1
    have haT := (mem_sdiff.mp ha).2
    have hb' : (b∈T ∧ b∉V) ∨ (b∈V ∧ b∉T) := by
      simpa [diff] using hb
    rcases hb' with hb'|hb'
    · rcases hed with hed|hed
      · exact (hb'.2 (hV a b hed haV)).elim
      · exact (haT (hT b a hed hb'.1)).elim
    · exact mem_sdiff.mpr hb'

noncomputable def movePart (edge : α→α→Prop) (x : α)
    (T V : Finset α) : Finset α :=
  part edge (diff T V) x

theorem move_facts {edge : α→α→Prop} {C T V : Finset α} {x : α}
    (hT : T∈basic C edge) (hV : V∈basic C edge)
    (hxT : x∉T) (hxV : x∈V) :
    let K := movePart edge x T V
    K⊆V\T ∧ x∈K ∧ T∪K∈basic C edge ∧ V\K∈basic C edge ∧
      diff (T∪K) (V\K)=diff T V := by
  classical
  have hTD := mem_basic.mp hT
  have hVD := mem_basic.mp hV
  have hxD : x∈diff T V := mem_union_right _ (mem_sdiff.mpr ⟨hxV,hxT⟩)
  let K := movePart edge x T V
  have hK : K⊆V\T := part_min edge (mem_sdiff.mpr ⟨hxV,hxT⟩)
    (pure_sign hTD.2 hVD.2)
  have hxK : x∈K := root_part edge hxD
  have hcl : ClosedPart edge (diff T V) K := part_closed _ _ _
  have hKV : K⊆V := fun a ha => (mem_sdiff.mp (hK ha)).1
  have hKT (a : α) : a∈K → a∉T := fun ha => (mem_sdiff.mp (hK ha)).2
  refine ⟨hK,hxK,mem_basic.mpr ⟨union_subset hTD.1 (hKV.trans hVD.1),?_⟩,
    mem_basic.mpr ⟨sdiff_subset.trans hVD.1,?_⟩,?_⟩
  · intro a b he ha
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_left _ (hTD.2 a b he ha)
    · have hbV := hVD.2 a b he (hKV ha)
      by_cases hbT : b∈T
      · exact mem_union_left _ hbT
      · have hbD : b∈diff T V := mem_union_right _ (mem_sdiff.mpr ⟨hbV,hbT⟩)
        exact mem_union_right _ (hcl.2 a ha b hbD (Or.inl he))
  · intro a b he ha
    obtain ⟨haV,haK⟩ := mem_sdiff.mp ha
    have hbV := hVD.2 a b he haV
    refine mem_sdiff.mpr ⟨hbV,?_⟩
    intro hbK
    by_cases haT : a∈T
    · exact hKT b hbK (hTD.2 a b he haT)
    · have haD : a∈diff T V := mem_union_right _ (mem_sdiff.mpr ⟨haV,haT⟩)
      exact haK (hcl.2 b hbK a haD (Or.inr he))
  · ext a
    have hh := @hKV a
    have hh' := hKT a
    simp only [diff,mem_union,mem_sdiff]
    tauto

def UpperWithin (H L : Finset (Finset α)) : Prop :=
  H⊆L ∧ ∀ T∈H, ∀ V∈L, T⊆V → V∈H

noncomputable def withBit (H : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  H.filter (fun T => x∈T)

noncomputable def withoutBit (H : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  H.filter (fun T => x∉T)

theorem bit_partition (H : Finset (Finset α)) (x : α) :
    (withoutBit H x).card+(withBit H x).card=H.card := by
  classical
  simpa [withoutBit,withBit,Nat.add_comm] using card_filter_add_card_filter_not (s:=H) (fun T => x∈T)

noncomputable def swapPair (edge : α→α→Prop) (x : α)
    (p : Finset α × Finset α) : Finset α × Finset α :=
  let K := movePart edge x p.1 p.2
  (p.1∪K,p.2\K)

theorem swap_diff {edge : α→α→Prop} {C T V : Finset α} {x : α}
    (hT : T∈basic C edge) (hV : V∈basic C edge)
    (hxT : x∉T) (hxV : x∈V) :
    movePart edge x (swapPair edge x (T,V)).1 (swapPair edge x (T,V)).2 =
      movePart edge x T V := by
  classical
  unfold swapPair movePart
  dsimp
  have h := (move_facts hT hV hxT hxV).2.2.2.2
  simpa [movePart] using congrArg (fun D => part edge D x) h

theorem swap_inverse {edge : α→α→Prop} {C T V : Finset α} {x : α}
    (hT : T∈basic C edge) (hV : V∈basic C edge)
    (hxT : x∉T) (hxV : x∈V) :
    let p := swapPair edge x (T,V)
    let K := movePart edge x p.1 p.2
    (p.1\K,p.2∪K)=(T,V) := by
  classical
  dsimp only
  rw [swap_diff hT hV hxT hxV]
  have hK := (move_facts hT hV hxT hxV).1
  apply Prod.ext
  · change (T∪movePart edge x T V)\movePart edge x T V=T
    ext a
    have h := @hK a
    simp only [mem_union,mem_sdiff] at h ⊢
    tauto
  · change (V\movePart edge x T V)∪movePart edge x T V=V
    ext a
    have h := @hK a
    simp only [mem_union,mem_sdiff] at h ⊢
    tauto

theorem bit_association (C : Finset α) (edge : α→α→Prop)
    (H : Finset (Finset α)) (hh : UpperWithin H (basic C edge)) (x : α) :
    H.card*(withBit (basic C edge) x).card ≤
      (basic C edge).card*(withBit H x).card := by
  classical
  let L := basic C edge
  have hcount : ((withoutBit H x).product (withBit L x)).card ≤
      ((withBit H x).product (withoutBit L x)).card := by
    apply card_le_card_of_injOn (swapPair edge x)
    · intro p hp
      obtain ⟨T,V⟩ := p
      have hp' := mem_product.mp hp
      have ht := mem_filter.mp hp'.1
      have hv := mem_filter.mp hp'.2
      have hf := move_facts (hh.1 ht.1) hv.1 ht.2 hv.2
      change (T∪movePart edge x T V,V\movePart edge x T V)∈_
      refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,mem_union_right _ hf.2.1⟩,
        mem_filter.mpr ⟨hf.2.2.2.1,?_⟩⟩
      · exact hh.2 T ht.1 _ hf.2.2.1 (subset_union_left)
      · intro hx
        exact (mem_sdiff.mp hx).2 hf.2.1
    · intro p hp q hq hpq
      obtain ⟨T,V⟩ := p
      obtain ⟨T',V'⟩ := q
      have ht := mem_filter.mp (mem_product.mp hp).1
      have hv := mem_filter.mp (mem_product.mp hp).2
      have ht' := mem_filter.mp (mem_product.mp hq).1
      have hv' := mem_filter.mp (mem_product.mp hq).2
      have hi := swap_inverse (hh.1 ht.1) hv.1 ht.2 hv.2
      have hi' := swap_inverse (hh.1 ht'.1) hv'.1 ht'.2 hv'.2
      dsimp only at hi hi'
      rw [← hi,← hi',hpq]
  simp only [Finset.product_eq_sprod,card_product] at hcount
  change H.card*(withBit L x).card ≤ L.card*(withBit H x).card
  rw [← bit_partition H x,← bit_partition L x]
  rw [add_mul,add_mul]
  have hr : (withBit H x).card*(withBit L x).card =
      (withBit L x).card*(withBit H x).card := Nat.mul_comm _ _
  rw [Nat.mul_comm (withBit H x).card (withoutBit L x).card] at hcount
  omega

theorem sum_bits (C : Finset α) (H : Finset (Finset α))
    (hC : ∀ T∈H,T⊆C) :
    (∑ x∈C,(withBit H x).card) = ∑ T∈H,T.card := by
  classical
  calc
    _ = ∑ x∈C,∑ T∈H, if x∈T then 1 else 0 := by simp only [withBit,card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ T∈H,∑ x∈C, if x∈T then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter]
      have he : C.filter (fun x => x∈T)=T := by
        ext x
        have hh := @hC T hT x
        simp only [mem_filter]
        tauto
      simp [he]

theorem upper_rank (C D : Finset α) (g : α→α)
    (hDC : D⊆C) (hgC : ∀ x∈C,g x∈C) (hg : Set.InjOn g (↑C:Set α))
    (H : Finset (Finset α)) (hh : UpperWithin H (basic C (edgeOf D g))) :
    C.card*H.card≤2*(∑ T∈H,T.card) := by
  classical
  let L := basic C (edgeOf D g)
  have h := Finset.sum_le_sum (s:=C) fun x _ => bit_association C (edgeOf D g) H hh x
  rw [← Finset.mul_sum,← Finset.mul_sum,
    sum_bits C L (fun T hT => (mem_basic.mp hT).1),
    sum_bits C H (fun T hT => (mem_basic.mp (hh.1 hT)).1)] at h
  have hb := basic_rank C D g hDC hgC hg
  change 2*(∑ T∈L,T.card)=C.card*L.card at hb
  have hn : 0<L.card := card_pos.mpr ⟨∅,empty_basic _ _⟩
  have hh' : (H.card*(∑ T∈L,T.card))*2 ≤ (L.card*(∑ T∈H,T.card))*2 :=
    Nat.mul_le_mul_right 2 h
  have he : (C.card*H.card)*L.card ≤ (2*(∑ T∈H,T.card))*L.card := by
    calc
      _ = H.card*(C.card*L.card) := by ac_rfl
      _ = H.card*(2*(∑ T∈L,T.card)) := by rw [hb]
      _ ≤ (L.card*(∑ T∈H,T.card))*2 := by simpa [mul_assoc,mul_comm,mul_left_comm] using hh'
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right he hn

end HornSingle
