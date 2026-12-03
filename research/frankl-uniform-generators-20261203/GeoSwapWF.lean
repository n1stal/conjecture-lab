import GeoMarkerWF
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklJoinImage
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

abbrev Extra (I : Type) {V : Type} (H : Finset V) := V ⊕ (I × ↥H)

def swapBit (H : Finset V) (z : V) (i : I) (A : Finset V) : Extra I H → Prop
  | Sum.inl x => if x∈H then z∈A else x∈A
  | Sum.inr (j,x) => if j=i then x.val∈A else z∈A

instance (H : Finset V) (z : V) (i : I) (A : Finset V) : DecidablePred (swapBit H z i A) := fun _=>Classical.propDecidable _

def swapRow (H : Finset V) (z : V) (i : I) (A : Finset V) : Finset (Extra I H) :=
  Finset.univ.filter (fun x=>swapBit H z i A x)

@[simp] theorem mem_swap (H : Finset V) (z : V) (i : I) (A : Finset V) (x : Extra I H) :
    x∈swapRow H z i A ↔ swapBit H z i A x := by simp [swapRow]

theorem swap_union (H : Finset V) (z : V) (i : I) (A B : Finset V) :
    swapRow H z i (A∪B)=swapRow H z i A∪swapRow H z i B := by
  ext x
  simp only [mem_swap,Finset.mem_union]
  cases x with
  | inl x => by_cases hx : x∈H <;> simp [swapBit,hx]
  | inr x => obtain ⟨j,x⟩ := x; by_cases h : j=i <;> simp [swapBit,h]

theorem swap_inj (H : Finset V) (z : V) (i : I) :
    Function.Injective (swapRow H z i) := by
  intro A B e
  ext x
  by_cases hx : x∈H
  · have h := congrArg (fun R => (Sum.inr (i,⟨x,hx⟩):Extra I H)∈R) e
    simpa [swapBit] using h.to_iff
  · have h := congrArg (fun R => (Sum.inl x:Extra I H)∈R) e
    simpa [swapBit,hx] using h.to_iff

def swapped (F : Finset (Finset V)) (H : Finset V) (z : V) (i : I) :=
  F.image (swapRow H z i)

theorem swapped_uc (F : Finset (Finset V)) (H : Finset V) (z : V) (i : I)
    (hF : FranklWeighted.UnionClosed F) : FranklWeighted.UnionClosed (swapped F H z i) := by
  intro A hA B hB
  obtain ⟨A,hA',rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B,hB',rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨A∪B,hF _ hA' _ hB',swap_union H z i A B⟩

theorem swapped_card (F : Finset (Finset V)) (H : Finset V) (z : V) (i : I) :
    (swapped F H z i).card=F.card := Finset.card_image_of_injective _ (swap_inj H z i)

theorem uc_biUnion (F : Finset (Finset V)) (hF : FranklWeighted.UnionClosed F)
    (S : Finset I) (hS : S.Nonempty) (A : I→Finset V) (hA : ∀ i∈S,A i∈F) :
    S.biUnion A∈F := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert i S hi ih =>
    rw [Finset.biUnion_insert]
    by_cases h : S.Nonempty
    · exact hF _ (hA i (Finset.mem_insert_self _ _)) _ (ih h (fun j hj=>hA j (Finset.mem_insert_of_mem hj)))
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simpa [he] using hA i (Finset.mem_insert_self _ _)

/-- A sharp elementary rank bound for the join of several swapped copies.
For two or more blocks the OR of the selected pattern is x∈C or z∈C.
Encode each nonempty pattern by a nonempty subset of the selected blocks;
when the OR vanishes, one fixed dummy nonempty pattern suffices. -/
theorem swapped_cross_rank (F : Finset (Finset V)) (hF : FranklWeighted.UnionClosed F)
    (H : Finset V) (z : V) (S : Finset I) (hS : 1<S.card) :
    (cross (swapped F H z) S).card ≤ F.card*(2^S.card-1)^H.card := by
  classical
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  let Pattern := ↥(S.powerset.erase ∅)
  let dummy : Pattern := ⟨{hs.choose},Finset.mem_erase.mpr ⟨by simp,Finset.mem_powerset.mpr (by simpa using hs.choose_spec)⟩⟩
  let decode (a : ↥F × (↥H→Pattern)) : Finset (Extra I H) :=
    Finset.univ.filter (fun u=> match u with
      | Sum.inl x => if x∈H then z∈a.1.val else x∈a.1.val
      | Sum.inr (j,x) => if j∈S then (z∈a.1.val ∨ x.val∈a.1.val) ∧ j∈(a.2 x).val else z∈a.1.val)
  have hsub : cross (swapped F H z) S ⊆ Finset.univ.image decode := by
    intro R hR
    obtain ⟨v,hv⟩ := mem_cross.mp hR
    have hex (i : I) : ∃ A∈F,swapRow H z i A=(v i).val := Finset.mem_image.mp (v i).prop
    choose A hA hswap using hex
    let C := S.biUnion A
    have hc : C∈F := uc_biUnion F hF S hs A (fun i _=>hA i)
    have hr (u : Extra I H) : u∈R ↔ ∃ i∈S,swapBit H z i (A i) u := by
      rw [←hv,Finset.mem_biUnion]
      simp only [←hswap,mem_swap]
    let P (x : ↥H) : Finset I := S.filter (fun j=>(Sum.inr (j,x):Extra I H)∈R)
    have hP (x : ↥H) : (P x).Nonempty ↔ z∈C ∨ x.val∈C := by
      constructor
      · rintro ⟨j,hj⟩
        have haj := (hr _).1 (Finset.mem_filter.mp hj).2
        obtain ⟨i,hi,hh⟩ := haj
        by_cases e : j=i
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨i,hi,by simpa [swapBit,e] using hh⟩)
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨i,hi,by simpa [swapBit,e] using hh⟩)
      · rintro (hz|hx)
        · obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
          have hne : (S.erase i).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem hi]
            omega
          obtain ⟨j,hj⟩ := hne
          have hj' := Finset.mem_erase.mp hj
          refine ⟨j,Finset.mem_filter.mpr ⟨hj'.2,(hr _).2 ⟨i,hi,?_⟩⟩⟩
          simp [swapBit,hj'.1,hzi]
        · obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
          refine ⟨i,Finset.mem_filter.mpr ⟨hi,(hr _).2 ⟨i,hi,?_⟩⟩⟩
          simp [swapBit,hxi]
    let f (x : ↥H) : Pattern := if h : (P x).Nonempty then
      ⟨P x,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp h,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩ else dummy
    refine Finset.mem_image.mpr ⟨(⟨C,hc⟩,f),Finset.mem_univ _,?_⟩
    ext u
    simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and]
    cases u with
    | inl x =>
      rw [hr]
      by_cases hx : x∈H <;> simp [hx,C,Finset.mem_biUnion,swapBit]
    | inr u =>
      obtain ⟨j,x⟩ := u
      change (if j∈S then (z∈C ∨ x.val∈C) ∧ j∈(f x).val else z∈C) ↔ (Sum.inr (j,x):Extra I H)∈R
      by_cases hj : j∈S
      · rw [show (if j∈S then (z∈C ∨ x.val∈C) ∧ j∈(f x).val else z∈C) = ((z∈C ∨ x.val∈C) ∧ j∈(f x).val) by simp [hj]]
        by_cases hp : (P x).Nonempty
        · have he : z∈C ∨ x.val∈C := (hP x).1 hp
          simp [he,f,hp,P,hj]
        · have hno : ¬(z∈C ∨ x.val∈C) := fun h=>hp ((hP x).2 h)
          have hnR : (Sum.inr (j,x):Extra I H)∉R := fun h=>hp ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
          simp [hno,hnR]
      · rw [show (if j∈S then (z∈C ∨ x.val∈C) ∧ j∈(f x).val else z∈C) = (z∈C) by simp [hj]]
        rw [hr]
        have hne (i : I) (hi : i∈S) : j≠i := fun e=>hj (e ▸ hi)
        simp only [swapBit]
        change z∈S.biUnion A ↔ _
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨i,hi,hz⟩
          exact ⟨i,hi,by simp [hne i hi,hz]⟩
        · rintro ⟨i,hi,hz⟩
          exact ⟨i,hi,by simpa [hne i hi] using hz⟩
  calc
    _ ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (↥F × (↥H→Pattern))).card := Finset.card_image_le
    _ = F.card*(2^S.card-1)^H.card := by
      rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset S)), Finset.card_powerset]

theorem pow_two_sub_le_three (n : ℕ) (hn : 0<n) : 2^n-1 ≤ 3^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; decide
    · have hn' : 0<n := Nat.pos_of_ne_zero h
      have hi := ih hn'
      have hsub : n-1+1=n := by omega
      conv_rhs => rw [show n+1-1=n by omega,←hsub,pow_succ]
      rw [pow_succ]
      have hpow : 0<2^n := by positivity
      have hpow' : 0<(3:ℕ)^(n-1) := by positivity
      omega

#print axioms swapped_cross_rank
#print axioms pow_two_sub_le_three
end FranklGeo
