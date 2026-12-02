module
public import CapeProjection
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv
variable {n : ℕ}

def countLE (U : Column n) (t : Fin n) : ℕ :=
  (U.filter (fun x => x ≤ t)).card

def countLT (U : Column n) (t : Fin n) : ℕ :=
  (U.filter (fun x => x < t)).card

theorem countLE_eq_LT (U : Column n) (t : Fin n) :
    countLE U t = countLT U t + if t ∈ U then 1 else 0 := by
  by_cases ht : t ∈ U
  · have h : U.filter (fun x => x ≤ t) =
        insert t (U.filter (fun x => x < t)) := by
      ext x; simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hx,hxt⟩
        rcases lt_or_eq_of_le hxt with hlt | he
        · exact Or.inr ⟨hx,hlt⟩
        · exact Or.inl he
      · rintro (rfl | ⟨hx,hxt⟩)
        · exact ⟨ht,le_rfl⟩
        · exact ⟨hx,hxt.le⟩
    unfold countLE countLT
    rw [h,Finset.card_insert_of_notMem (by simp)]
    simp [ht]
  · have h : U.filter (fun x => x ≤ t) = U.filter (fun x => x < t) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx,hxt⟩
        exact ⟨hx,lt_of_le_of_ne hxt (fun e => ht (e ▸ hx))⟩
      · rintro ⟨hx,hxt⟩; exact ⟨hx,hxt.le⟩
    unfold countLE countLT
    simp [h,ht]

theorem adjacency_gap {i j : Fin n} (h : j.val = i.val+1) :
    ∀ t : Fin n, ¬ (i<t ∧ t<j) := by
  intro t ht
  have h1 : i.val < t.val := ht.1
  have h2 : t.val < j.val := ht.2
  omega

theorem adjacent_lt_iff_le {i j x : Fin n} (h : j.val = i.val+1) :
    x < j ↔ x ≤ i := by
  change x.val < j.val ↔ x.val ≤ i.val
  omega

theorem countLE_next {i j : Fin n} (h : j.val = i.val+1) (U : Column n) :
    countLE U j = countLE U i + if j ∈ U then 1 else 0 := by
  rw [countLE_eq_LT]
  congr 1
  unfold countLT countLE
  congr 1
  ext x; simp [adjacent_lt_iff_le h]

theorem countLT_swap {i j : Fin n} (h : i < j) (U : Column n) :
    countLT (colEquiv (Equiv.swap i j) U) i = countLT U i := by
  unfold countLT
  change ((U.map (Equiv.swap i j).toEmbedding).filter (fun x => x < i)).card = _
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  ext x
  by_cases hxi : x=i
  · subst x; simp [not_lt_of_ge h.le]
  by_cases hxj : x=j
  · subst x; simp [not_lt_of_ge h.le]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem countLE_swap_at {i j : Fin n} (hij : i < j) (U : Column n) :
    countLE (colEquiv (Equiv.swap i j) U) i =
      countLT U i + if j ∈ U then 1 else 0 := by
  rw [countLE_eq_LT,countLT_swap hij]
  simp [col_swap_mem]

theorem countLE_swap_other {i j t : Fin n} (h : j.val = i.val+1) (ht : t≠i)
    (U : Column n) :
    countLE (colEquiv (Equiv.swap i j) U) t = countLE U t := by
  unfold countLE
  change ((U.map (Equiv.swap i j).toEmbedding).filter (fun x => x ≤ t)).card = _
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  ext x
  have he : i ≤ t ↔ j ≤ t := by
    have hnv : t.val ≠ i.val := fun h => ht (Fin.ext h)
    change i.val ≤ t.val ↔ j.val ≤ t.val
    omega
  by_cases hxi : x=i
  · subst x; simp [he]
  by_cases hxj : x=j
  · subst x; simp [he]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem prefix_swap {w : Equiv.Perm (Fin n)} (i j : Fin n) (k : ℕ) :
    wPrefix (w.trans (Equiv.swap i j)) k = colEquiv (Equiv.swap i j) (wPrefix w k) := by
  unfold wPrefix
  change _ = ((Finset.univ.filter (fun i : Fin n => i.val < k)).map w.toEmbedding).map (Equiv.swap i j).toEmbedding
  rw [Finset.map_map]
  rfl

theorem prefix_no_j_only {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hasc : w.symm i < w.symm j) (k : ℕ) :
    j ∈ wPrefix w k → i ∈ wPrefix w k := by
  intro hj
  unfold wPrefix at hj ⊢
  obtain ⟨a,ha,haj⟩ := Finset.mem_map.mp hj
  have hwa : w a = j := haj
  have hae : a = w.symm j := by rw [← hwa,w.symm_apply_apply]
  refine Finset.mem_map.mpr ⟨w.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    w.apply_symm_apply i⟩
  have hlt := (Finset.mem_filter.mp ha).2
  rw [hae] at hlt
  exact Nat.lt_trans (show (w.symm i).val < (w.symm j).val from hasc) hlt

theorem allowed_countLT {A U : Column n} (h : ∀ t : Fin n, countLE A t ≤ countLE U t)
    (i : Fin n) : countLT A i ≤ countLT U i := by
  by_cases hi : i.val = 0
  · have hA : A.filter (fun x => x < i) = ∅ := by
      ext x; simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      intro hx; have hlt : x.val < i.val := hx.2; omega
    have hU : U.filter (fun x => x < i) = ∅ := by
      ext x; simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      intro hx; have hlt : x.val < i.val := hx.2; omega
    simp [countLT,hA,hU]
  · let t : Fin n := ⟨i.val-1, by omega⟩
    have ht : i.val = t.val+1 := by dsimp [t]; omega
    have h1 : countLT A i = countLE A t := by
      unfold countLT countLE
      congr 1
      ext x; simp [adjacent_lt_iff_le ht]
    have h2 : countLT U i = countLE U t := by
      unfold countLT countLE
      congr 1
      ext x; simp [adjacent_lt_iff_le ht]
    rw [h1,h2]; exact h t

theorem allowed_before_after {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val = i.val+1) (hasc : w.symm i < w.symm j)
    (U : Column n) (hU : columnAllowed w U) :
    columnAllowed (w.trans (Equiv.swap i j)) U := by
  have hij : i<j := by change i.val<j.val; omega
  intro t
  change countLE (wPrefix (w.trans (Equiv.swap i j)) U.card) t ≤ countLE U t
  rw [prefix_swap]
  by_cases ht : t=i
  · subst t
    rw [countLE_swap_at hij]
    have ho : countLE (wPrefix w U.card) i ≤ countLE U i := hU i
    rw [countLE_eq_LT] at ho
    have hp := prefix_no_j_only hasc U.card
    by_cases hj : j ∈ wPrefix w U.card
    · have hi := hp hj
      simpa [hi,hj] using ho
    · by_cases hi : i ∈ wPrefix w U.card <;> simp [hi,hj] at ho ⊢ <;> omega
  · rw [countLE_swap_other hadj ht]
    exact hU t

theorem allowed_after_before_if_no_j_only {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val = i.val+1) (hasc : w.symm i < w.symm j)
    (U : Column n) (hU : columnAllowed (w.trans (Equiv.swap i j)) U)
    (hno : j∈U → i∈U) : columnAllowed w U := by
  have hij : i<j := by change i.val<j.val; omega
  intro t
  change countLE (wPrefix w U.card) t ≤ countLE U t
  let A := wPrefix w U.card
  let A' := colEquiv (Equiv.swap i j) A
  have hs (x : Fin n) : countLE A' x ≤ countLE U x := by
    have h := hU x
    change countLE (wPrefix (w.trans (Equiv.swap i j)) U.card) x ≤ countLE U x at h
    rw [prefix_swap] at h
    exact h
  by_cases ht : t=i
  · subst t
    change countLE A i ≤ countLE U i
    by_cases ha : i ∈ A
    · by_cases hb : j ∈ A
      · have h := hs i
        rw [show countLE A' i = countLE A i by
          rw [show A'=A from col_swap_both A ha hb]] at h
        exact h
      · by_cases hu : j ∈ U
        · have hiu := hno hu
          have hlt := allowed_countLT hs i
          rw [show countLT A' i=countLT A i from countLT_swap hij A] at hlt
          rw [countLE_eq_LT,countLE_eq_LT]
          simp [ha,hiu,hlt]
        · have h := hs j
          rw [show countLE A' j = countLE A j from countLE_swap_other hadj (ne_of_gt hij) A] at h
          rw [countLE_next hadj A,countLE_next hadj U] at h
          simpa [hb,hu] using h
    · have hb : j ∉ A := fun h => ha (prefix_no_j_only hasc U.card h)
      have h := hs i
      rw [show countLE A' i = countLE A i by
        rw [countLE_swap_at hij,countLE_eq_LT A i]
        simp [ha,hb]] at h
      exact h
  · have h := hs t
    rw [show countLE A' t = countLE A t from countLE_swap_other hadj ht A] at h
    exact h

theorem allowed_after_swap {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val = i.val+1) (hasc : w.symm i < w.symm j)
    (U : Column n) (hU : columnAllowed (w.trans (Equiv.swap i j)) U) :
    columnAllowed (w.trans (Equiv.swap i j)) (colEquiv (Equiv.swap i j) U) := by
  have hij : i<j := by change i.val<j.val; omega
  let A := wPrefix (w.trans (Equiv.swap i j)) U.card
  have hs (t : Fin n) : countLE A t ≤ countLE U t := hU t
  have hA : i∈A → j∈A := by
    intro hi
    change i∈wPrefix (w.trans (Equiv.swap i j)) U.card at hi
    rw [prefix_swap,col_swap_mem] at hi
    simp only [Equiv.swap_apply_left] at hi
    change j∈wPrefix (w.trans (Equiv.swap i j)) U.card
    rw [prefix_swap,col_swap_mem,Equiv.swap_apply_right]
    exact prefix_no_j_only hasc U.card hi
  intro t
  change countLE (wPrefix (w.trans (Equiv.swap i j)) (colEquiv (Equiv.swap i j) U).card) t
    ≤ countLE (colEquiv (Equiv.swap i j) U) t
  rw [← colCard (Equiv.swap i j) U]
  change countLE A t ≤ countLE (colEquiv (Equiv.swap i j) U) t
  by_cases ht : t=i
  · subst t
    rw [countLE_swap_at hij]
    by_cases huj : j∈U
    · have h := hs i
      rw [countLE_eq_LT U i] at h
      by_cases hui : i∈U <;> simp [huj,hui] at h ⊢ <;> omega
    · by_cases hui : i∈U
      · by_cases hai : i∈A
        · have haj := hA hai
          have h := hs j
          rw [countLE_next hadj A,countLE_next hadj U,countLE_eq_LT U i] at h
          simp [haj,huj,hui] at h ⊢
          omega
        · have h := allowed_countLT hs i
          rw [countLE_eq_LT A i]
          simpa [hai,huj] using h
      · have h := hs i
        rw [countLE_eq_LT U i] at h
        simpa [huj,hui] using h
  · rw [countLE_swap_other hadj ht]
    exact hs t

theorem allowed_swap_twice {i j : Fin n} (U : Column n) :
    colEquiv (Equiv.swap i j) (colEquiv (Equiv.swap i j) U) = U := by
  ext x; simp [col_swap_mem]

theorem allowed_after_iff {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val = i.val+1) (hasc : w.symm i < w.symm j) (U : Column n) :
    columnAllowed (w.trans (Equiv.swap i j)) U ↔
      columnAllowed w U ∨ columnAllowed w (colEquiv (Equiv.swap i j) U) := by
  constructor
  · intro h
    by_cases hno : j∈U → i∈U
    · exact Or.inl (allowed_after_before_if_no_j_only hadj hasc U h hno)
    · push Not at hno
      right
      apply allowed_after_before_if_no_j_only hadj hasc _
        (allowed_after_swap hadj hasc U h)
      intro hu
      rw [col_swap_mem,Equiv.swap_apply_right] at hu
      exact False.elim (hno.2 hu)
  · rintro (h | h)
    · exact allowed_before_after hadj hasc U h
    · have hn := allowed_before_after hadj hasc _ h
      have ht := allowed_after_swap hadj hasc _ hn
      rwa [allowed_swap_twice] at ht

/-- When the test column has no upper-only label, its admissibility is
unchanged by the increasing simple reflection. -/
theorem allowed_unchanged {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val = i.val+1) (hasc : w.symm i < w.symm j)
    (U : Column n) (hno : j∈U → i∈U) :
    columnAllowed (w.trans (Equiv.swap i j)) U ↔ columnAllowed w U :=
  ⟨fun h => allowed_after_before_if_no_j_only hadj hasc U h hno,
    allowed_before_after hadj hasc U⟩


end
end CapeZemel
