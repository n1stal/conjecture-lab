module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {I V:Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Number of vertices in a pair group whose non-neighbor type at the first
anchor is the specified finite subset. -/
def typeCount (X:I→I→Finset V) (T:I→V→Finset V) (i j:I) (A:Finset V) : ℕ :=
  ((X i j).filter fun a=>T i a=A).card

omit [Fintype I] [DecidableEq I] in
theorem typeCount_le (X:I→I→Finset V) (T:I→V→Finset V) (i j:I) (A:Finset V) :
    typeCount X T i j A ≤ (X i j).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

omit [Fintype I] [DecidableEq I] in
theorem typeCount_pos (X:I→I→Finset V) (T:I→V→Finset V) {i j:I} {a:V}
    (ha:a∈X i j) : 0 < typeCount X T i j (T i a) := by
  exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem typeCount_all (X:I→I→Finset V) (T:I→V→Finset V) {i j:I} {A:Finset V}
    (h:typeCount X T i j A=(X i j).card) {a:V} (ha:a∈X i j) : T i a=A := by
  have he : (X i j).filter (fun a=>T i a=A)=X i j :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  have haa : a∈(X i j).filter (fun a=>T i a=A) := by rw [he]; exact ha
  exact (Finset.mem_filter.mp haa).2

structure TypeConditions (X:I→I→Finset V) (T:I→V→Finset V)
    (C:I→Finset V) (anchor:I→V) (s w:ℕ) : Prop where
  symm : ∀ i j, X i j=X j i
  size : ∀ i j, i≠j→(X i j).card=s
  spos : 0<s
  lower : w≤2*s
  anchor_mem : ∀ i,anchor i∈C i
  private_size : ∀ i,(C i).card=w
  fits : ∀ i j a,i≠j→a∈X i j→T i a⊆((C i).erase (anchor i))
  both_size : ∀ i j a,i≠j→a∈X i j→(T i a).card+(T j a).card≤w
  cap : ∀ i A, (∑ j∈Finset.univ.erase i,typeCount X T i j A)≤A.card
  cross : ∀ i j k a,i≠j→i≠k→j≠k→a∈X i j→
    typeCount X T i k (T i a)+typeCount X T j k (T j a)=s
  type_disj : ∀ i j k a b,i≠j→i≠k→j≠k→a∈X i j→b∈X i k→
    T i a≠T i b→Disjoint (T i a) (T i b)

variable {X:I→I→Finset V} {T:I→V→Finset V} {C:I→Finset V}
    {anchor:I→V} {s w:ℕ}

theorem two_cap (H:TypeConditions X T C anchor s w) {i j k:I}
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) (A:Finset V) :
    typeCount X T i j A + typeCount X T i k A ≤ A.card := by
  have hsub : ({j,k}:Finset I) ⊆ Finset.univ.erase i := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · simp [hij.symm]
    · simp [hik.symm]
  exact (show typeCount X T i j A + typeCount X T i k A ≤
      ∑ l∈Finset.univ.erase i,typeCount X T i l A by
    simpa [hjk] using Finset.sum_le_sum_of_subset_of_nonneg (f:=fun l=>typeCount X T i l A) hsub (fun _ _ _ => Nat.zero_le _)).trans (H.cap i A)

/-- Every type in a shared pair group must occur in every other group
incident to the same anchor. Otherwise the capacity on the remaining two
anchors exceeds w. -/
theorem type_matched (H:TypeConditions X T C anchor s w) {i j k:I} {a:V}
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) (ha:a∈X i j) :
    0 < typeCount X T i k (T i a) := by
  by_contra! hn
  have hc := H.cross i j k a hij hik hjk ha
  have hall : typeCount X T j k (T j a)=(X j k).card := by
    rw [H.size j k hjk]
    omega
  have hbex : (X j k).Nonempty := Finset.card_pos.mp (by simpa [H.size j k hjk] using H.spos)
  obtain ⟨b,hb⟩ := hbex
  have htype : T j b=T j a := typeCount_all X T hall hb
  have haj : a∈X j i := H.symm i j ▸ ha
  have hp := typeCount_pos X T haj
  have hcapj := two_cap H hij.symm hjk hik (T j a)
  have hcb := H.cross j k i b hjk hij.symm hik.symm hb
  rw [htype] at hcb
  have hbk : b∈X k j := H.symm j k ▸ hb
  have hpb := typeCount_pos X T hbk
  have hcapk := two_cap H hjk.symm hik.symm hij.symm (T k b)
  have hboth := H.both_size j k b hjk hb
  rw [htype] at hboth
  have hs := H.size j k hjk
  have hl := H.lower
  omega

/-- All distinct types at a fixed anchor are disjoint, even when taken from
one pair group, because each type has a representative in another group. -/
theorem types_disjoint (H:TypeConditions X T C anchor s w) (hI:3≤Fintype.card I)
    {i j k:I} {a b:V} (hij:i≠j) (hik:i≠k)
    (ha:a∈X i j) (hb:b∈X i k) (hne:T i a≠T i b) :
    Disjoint (T i a) (T i b) := by
  by_cases hjk : j=k
  · subst k
    have hcard : 0 < ((Finset.univ.erase i).erase j).card := by
      have hj : j∈Finset.univ.erase i := by simp [hij.symm]
      rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp only [Finset.card_univ]
      omega
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hcard
    have hki : k≠i := by simpa using (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k≠j := (Finset.mem_erase.mp hk).1
    have hm := type_matched H hij hki.symm hkj.symm ha
    obtain ⟨c,hc⟩ := Finset.card_pos.mp hm
    obtain ⟨hc1,hc2⟩ := Finset.mem_filter.mp hc
    have hh := H.type_disj i k j c b hki.symm hij hkj hc1 hb (by rw [hc2]; exact hne)
    rwa [hc2] at hh
  · exact H.type_disj i j k a b hij hik hjk ha hb hne

end Fajtlowicz
