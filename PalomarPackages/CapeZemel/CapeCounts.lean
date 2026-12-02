module
public import CapeRelabel
public import CapeAdjacent
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

open Equiv
@[expose] public section
namespace CapeZemel
noncomputable section
open BracketMatching
variable {n : ℕ}

def keyShort (D : Column n) {S : Column n} (M : BracketMatching S) : Column n :=
  D ∪ M.rights

def keyLong (D : Column n) {S : Column n} (M : BracketMatching S) : Column n :=
  D ∪ (S \ M.lefts)

def MatchAdmissible (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (M : BracketMatching S) : Prop :=
  D.card + M.arcs.card = k ∧ D.card + (S.card-M.arcs.card) = l ∧
    columnAllowed w (keyShort D M) ∧ columnAllowed w (keyLong D M)

def matchingCount (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ) : ℕ :=
  Nat.card {M : BracketMatching S // MatchAdmissible w S D k l M}

theorem count_iff (w v : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (h : ∀ M : BracketMatching S, MatchAdmissible w S D k l M ↔
      MatchAdmissible v S D k l M) :
    matchingCount w S D k l = matchingCount v S D k l := by
  exact Nat.card_congr (Equiv.subtypeEquivProp (funext fun M => propext (h M)))

theorem count_unchanged {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (S D : Column n) (k l : ℕ)
    (hno : ∀ M : BracketMatching S, (j∈keyShort D M → i∈keyShort D M) ∧
      (j∈keyLong D M → i∈keyLong D M)) :
    matchingCount (w.trans (Equiv.swap i j)) S D k l =
      matchingCount w S D k l := by
  apply count_iff
  intro M
  unfold MatchAdmissible
  rw [allowed_unchanged hadj hasc _ (hno M).1,
    allowed_unchanged hadj hasc _ (hno M).2]

theorem count_unchanged_absent_or_double {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (S D : Column n) (k l : ℕ)
    (h : i∈D ∨ j∉S ∧ j∉D) :
    matchingCount (w.trans (Equiv.swap i j)) S D k l =
      matchingCount w S D k l := by
  apply count_unchanged hadj hasc S D k l
  intro M
  rcases h with hi | ⟨hjs,hjd⟩
  · exact ⟨fun _ => Finset.mem_union_left _ hi,fun _ => Finset.mem_union_left _ hi⟩
  · constructor
    · intro hj
      rcases Finset.mem_union.mp hj with h | h
      · exact False.elim (hjd h)
      · exact False.elim (hjs (M.rights_sub h))
    · intro hj
      rcases Finset.mem_union.mp hj with h | h
      · exact False.elim (hjd h)
      · exact False.elim (hjs (Finset.mem_sdiff.mp h).1)

theorem map_short {S D : Column n} (M : BracketMatching S)
    (f : Equiv.Perm (Fin n)) (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    keyShort (D.map f.toEmbedding) (M.relabel f ho) =
      (keyShort D M).map f.toEmbedding := by
  simp [keyShort, Finset.map_union]

theorem map_long {S D : Column n} (M : BracketMatching S)
    (f : Equiv.Perm (Fin n)) (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    keyLong (D.map f.toEmbedding) (M.relabel f ho) =
      (keyLong D M).map f.toEmbedding := by
  simp [keyLong,Finset.map_union,Finset.map_sdiff]

/-- Source count is invariant under swapping adjacent labels at a symmetric
(simple-reflection saturated) Schubert prefix, if at most one is singleton. -/
theorem count_after_swap {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (S D : Column n) (k l : ℕ) (hS : ¬ (i∈S ∧ j∈S)) :
    matchingCount (w.trans (Equiv.swap i j)) S D k l =
      matchingCount (w.trans (Equiv.swap i j)) (S.map (Equiv.swap i j).toEmbedding)
        (D.map (Equiv.swap i j).toEmbedding) k l := by
  let wp := w.trans (Equiv.swap i j)
  let f := Equiv.swap i j
  let ho := adjacent_swap_order S hadj hS
  let e := BracketMatching.relabelEquiv S f ho
  have he (M : BracketMatching S) :
      MatchAdmissible wp S D k l M ↔
      MatchAdmissible wp (S.map f.toEmbedding) (D.map f.toEmbedding) k l (e M) := by
    unfold MatchAdmissible
    change _ ↔ (D.map f.toEmbedding).card + (M.relabel f ho).arcs.card = k ∧
      (D.map f.toEmbedding).card + ((S.map f.toEmbedding).card-(M.relabel f ho).arcs.card) = l ∧
      columnAllowed wp (keyShort (D.map f.toEmbedding) (M.relabel f ho)) ∧
      columnAllowed wp (keyLong (D.map f.toEmbedding) (M.relabel f ho))
    rw [Finset.card_map,Finset.card_map,relabel_card,map_short,map_long]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    all_goals
      constructor
      · intro h
        exact allowed_after_swap hadj hasc _ h
      · intro h
        have h' := allowed_after_swap hadj hasc _ h
        change columnAllowed wp (colEquiv f (colEquiv f _)) at h'
        rwa [allowed_swap_twice] at h'
  exact Nat.card_congr (e.subtypeEquiv he)

def HasLocal {S : Column n} (i j : Fin n) (M : BracketMatching S) : Prop :=
  (i,j)∈M.arcs

def localCount (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (i j : Fin n) : ℕ :=
  Nat.card {M : BracketMatching S // MatchAdmissible w S D k l M ∧ HasLocal i j M}

def nonlocalCount (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (i j : Fin n) : ℕ :=
  Nat.card {M : BracketMatching S // MatchAdmissible w S D k l M ∧ ¬HasLocal i j M}

theorem count_partition (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (i j : Fin n) :
    matchingCount w S D k l = localCount w S D k l i j + nonlocalCount w S D k l i j := by
  classical
  let A := {M : BracketMatching S // MatchAdmissible w S D k l M}
  let e : A ≃ ({M : A // HasLocal i j M.val} ⊕ {M : A // ¬HasLocal i j M.val}) :=
    (Equiv.sumCompl (fun M : A => HasLocal i j M.val)).symm
  let e1 : {M : A // HasLocal i j M.val} ≃
      {M : BracketMatching S // MatchAdmissible w S D k l M ∧ HasLocal i j M} := {
    toFun M := ⟨M.val.val,M.val.property,M.property⟩
    invFun M := ⟨⟨M.val,M.property.1⟩,M.property.2⟩
    left_inv M := rfl
    right_inv M := rfl }
  let e2 : {M : A // ¬HasLocal i j M.val} ≃
      {M : BracketMatching S // MatchAdmissible w S D k l M ∧ ¬HasLocal i j M} := {
    toFun M := ⟨M.val.val,M.val.property,M.property⟩
    invFun M := ⟨⟨M.val,M.property.1⟩,M.property.2⟩
    left_inv M := rfl
    right_inv M := rfl }
  unfold matchingCount localCount nonlocalCount
  rw [Nat.card_congr (e.trans (e1.sumCongr e2)),Nat.card_sum]

theorem nonlocal_after {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (S D : Column n) (k l : ℕ) (hi : i∈S) (hj : j∈S)
    (hid : i∉D) (hjd : j∉D) :
    nonlocalCount (w.trans (Equiv.swap i j)) S D k l i j =
      nonlocalCount w S D k l i j := by
  have hij : i<j := by change i.val<j.val; omega
  have hgap : ∀ z ∈ S, ¬(i<z ∧ z<j) := fun z _ => adjacency_gap hadj z
  apply Nat.card_congr
  apply Equiv.subtypeEquivProp
  funext M; apply propext
  by_cases hloc : HasLocal i j M
  · simp [hloc]
  have hshort : j∈keyShort D M → i∈keyShort D M := by
    intro hj'
    by_contra hi'
    have hjr : j∈M.rights := by simpa [keyShort,hjd] using hj'
    have hir : i∉M.rights := by simpa [keyShort,hid] using hi'
    exact hloc (adjacent_right_only_local M hi hij hgap hjr hir)
  have hlong : j∈keyLong D M → i∈keyLong D M := by
    intro hj'
    by_contra hi'
    have hjl : j∉M.lefts := by simpa [keyLong,hjd,hj] using hj'
    have hil : i∈M.lefts := by simpa [keyLong,hid,hi] using hi'
    exact hloc (adjacent_left_only_local M hj hij hgap hil hjl)
  simp [hloc,MatchAdmissible,allowed_unchanged hadj hasc _ hshort,
    allowed_unchanged hadj hasc _ hlong]

theorem remove_short {S D : Column n} (M : BracketMatching S) {i j : Fin n}
    (hpair : (i,j)∈M.arcs) :
    keyShort D M = keyShort (insert j D) (M.removeAdjacent hpair) := by
  have hj : j∈M.rights := Finset.mem_image.mpr ⟨(i,j),hpair,rfl⟩
  unfold keyShort
  rw [removeAdjacent_rights]
  ext x
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
  by_cases hx : x=j
  · subst x; simp [hj]
  · simp [hx]

theorem remove_long {S D : Column n} (M : BracketMatching S) {i j : Fin n}
    (hpair : (i,j)∈M.arcs) :
    keyLong D M = keyLong (insert j D) (M.removeAdjacent hpair) := by
  have hi : i∈M.lefts := Finset.mem_image.mpr ⟨(i,j),hpair,rfl⟩
  have hj : j∈M.rights := Finset.mem_image.mpr ⟨(i,j),hpair,rfl⟩
  have hjs : j∈S := M.rights_sub hj
  have hjl : j∉M.lefts := fun h => (Finset.disjoint_left.mp M.lefts_disjoint_rights) h hj
  have hij := M.ordered (i,j) hpair
  unfold keyLong
  rw [removeAdjacent_lefts]
  ext x
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase]
  by_cases hxj : x = j
  · subst x; simp [hjs,hjl]
  by_cases hxi : x = i
  · subst x; simp [hi,hxj]
  simp [hxj,hxi]

theorem remove_shape {S D : Column n} (M : BracketMatching S) {i j : Fin n}
    (hpair : (i,j)∈M.arcs) (hjd : j∉D) (k l : ℕ) :
    (D.card+M.arcs.card=k ∧ D.card+(S.card-M.arcs.card)=l) ↔
      ((insert j D).card+(M.removeAdjacent hpair).arcs.card=k ∧
       (insert j D).card+(((S.erase i).erase j).card-(M.removeAdjacent hpair).arcs.card)=l) := by
  have hs := M.endpoints (i,j) hpair
  have hij := M.ordered (i,j) hpair
  have hne : j≠i := (ne_of_lt hij).symm
  have hca : 1≤M.arcs.card := Finset.card_pos.mpr ⟨_,hpair⟩
  have hdis := M.lefts_disjoint_rights
  have hsum : 2*M.arcs.card≤S.card := by
    have hs' := Finset.card_le_card (show M.lefts∪M.rights⊆S from Finset.union_subset M.lefts_sub M.rights_sub)
    rw [Finset.card_union_of_disjoint hdis,M.lefts_card,M.rights_card] at hs'
    omega
  simp only [Finset.card_insert_of_notMem hjd,removeAdjacent,Finset.card_erase_of_mem hpair,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,hs.2⟩),Finset.card_erase_of_mem hs.1]
  omega

theorem local_eq_removed (w : Equiv.Perm (Fin n)) (S D : Column n) (k l : ℕ)
    (i j : Fin n) (hi : i∈S) (hj : j∈S) (hij : i<j)
    (hadj : j.val=i.val+1) (hjd : j∉D) :
    localCount w S D k l i j =
      matchingCount w ((S.erase i).erase j) (insert j D) k l := by
  let hgap : ∀ z ∈ S, ¬(i<z ∧ z<j) := fun z _ => adjacency_gap hadj z
  let e : {M : BracketMatching S // HasLocal i j M} ≃ BracketMatching ((S.erase i).erase j) := {
    toFun M := M.val.removeAdjacent M.property
    invFun M := ⟨addAdjacent hi hj hij hgap M,Finset.mem_insert_self _ _⟩
    left_inv M := Subtype.ext (add_removeAdjacent M.val hi hj hij hgap M.property)
    right_inv M := remove_addAdjacent hi hj hij hgap M }
  have hM (M : {M : BracketMatching S // HasLocal i j M}) :
      MatchAdmissible w S D k l M.val ↔
      MatchAdmissible w ((S.erase i).erase j) (insert j D) k l (e M) := by
    unfold MatchAdmissible
    change _ ↔ _ ∧ _ ∧ columnAllowed w (keyShort (insert j D) (M.val.removeAdjacent M.property)) ∧
      columnAllowed w (keyLong (insert j D) (M.val.removeAdjacent M.property))
    rw [← remove_short M.val M.property,← remove_long M.val M.property]
    simp only [← and_assoc]
    rw [remove_shape M.val M.property hjd k l]
    rfl
  let epre : {M : BracketMatching S // MatchAdmissible w S D k l M ∧ HasLocal i j M} ≃
      {M : {M : BracketMatching S // HasLocal i j M} // MatchAdmissible w S D k l M.val} := {
    toFun M := ⟨⟨M.val,M.property.2⟩,M.property.1⟩
    invFun M := ⟨M.val.val,M.property,M.val.property⟩
    left_inv M := rfl
    right_inv M := rfl }
  exact Nat.card_congr (epre.trans (e.subtypeEquiv hM))

end
end CapeZemel
