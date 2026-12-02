module
public import CapeCounts
public import CapeSource
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv BracketMatching
variable {n : ℕ}

theorem map_erase_pair_same (S : Column n) (i j : Fin n) :
    (((S.erase i).erase j).map (Equiv.swap i j).toEmbedding) = (S.erase i).erase j := by
  ext x
  change x ∈ colEquiv (Equiv.swap i j) ((S.erase i).erase j) ↔ _
  rw [col_swap_mem]
  by_cases hxi : x=i
  · subst x; simp
  by_cases hxj : x=j
  · subst x; simp
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem map_insert_lower (D : Column n) {i j : Fin n}
    (hid : i∉D) (hjd : j∉D) :
    (insert i D).map (Equiv.swap i j).toEmbedding = insert j D := by
  ext x
  change x ∈ colEquiv (Equiv.swap i j) (insert i D) ↔ _
  rw [col_swap_mem]
  by_cases hxi : x=i
  · subst x; simp [hjd,hid,eq_comm]
  by_cases hxj : x=j
  · subst x; simp
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj,hxi,hxj]

theorem count_middle {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (S D : Column n) (k l : ℕ) (hi : i∈S) (hj : j∈S)
    (hid : i∉D) (hjd : j∉D) :
    matchingCount (w.trans (Equiv.swap i j)) S D k l +
      matchingCount w ((S.erase i).erase j) (insert j D) k l =
    matchingCount w S D k l +
      matchingCount w ((S.erase i).erase j) (insert i D) k l := by
  have hij : i<j := by change i.val < j.val; omega
  let wp := w.trans (Equiv.swap i j)
  have hp1 := count_partition wp S D k l i j
  have hp2 := count_partition w S D k l i j
  have hnl := nonlocal_after hadj hasc S D k l hi hj hid hjd
  have hl1 := local_eq_removed wp S D k l i j hi hj hij hadj hjd
  have hl2 := local_eq_removed w S D k l i j hi hj hij hadj hjd
  let S' := (S.erase i).erase j
  have hswap := count_after_swap hadj hasc S' (insert i D) k l (by simp [S'])
  rw [show S'.map (Equiv.swap i j).toEmbedding = S' from map_erase_pair_same S i j,
    map_insert_lower D hid hjd] at hswap
  have hup := count_unchanged_absent_or_double hadj hasc S' (insert i D) k l
    (.inl (Finset.mem_insert_self _ _))
  change matchingCount wp S' (insert i D) k l = _ at hup
  change matchingCount wp S' (insert i D) k l =
    matchingCount wp S' (insert j D) k l at hswap
  have hloc : matchingCount wp S' (insert j D) k l =
    matchingCount w S' (insert i D) k l := hswap.symm.trans hup
  change matchingCount wp S D k l + matchingCount w S' (insert j D) k l =
    matchingCount w S D k l + matchingCount w S' (insert i D) k l
  dsimp [wp,S'] at *
  omega

def singles (η : Fin n → ℕ) : Column n := Finset.univ.filter (fun i => η i=1)
def doubles (η : Fin n → ℕ) : Column n := Finset.univ.filter (fun i => η i=2)

@[simp] theorem mem_singles (η : Fin n → ℕ) (i : Fin n) :
    i∈singles η ↔ η i=1 := by simp [singles]
@[simp] theorem mem_doubles (η : Fin n → ℕ) (i : Fin n) :
    i∈doubles η ↔ η i=2 := by simp [doubles]

theorem singles_disjoint_doubles (η : Fin n → ℕ) : Disjoint (singles η) (doubles η) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [mem_singles,mem_doubles] at hi hj
  omega

def matchingCoeff (w : Equiv.Perm (Fin n)) (k l : ℕ) (η : Fin n → ℕ) : ℤ :=
  matchingCount w (singles η) (doubles η) k l

theorem singles_swap (η : Fin n → ℕ) (i j : Fin n) :
    singles (η ∘ Equiv.swap i j) = (singles η).map (Equiv.swap i j).toEmbedding := by
  ext x
  simp [singles]

theorem doubles_swap (η : Fin n → ℕ) (i j : Fin n) :
    doubles (η ∘ Equiv.swap i j) = (doubles η).map (Equiv.swap i j).toEmbedding := by
  ext x
  simp [doubles]

theorem replaceTwo_self {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ) :
    replaceTwo η i j (η i) (η j) = η := by
  funext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij]
  simp [replaceTwo,hxj]

theorem replaceTwo_swap {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ) :
    replaceTwo η i j (η j) (η i) = η ∘ Equiv.swap i j := by
  funext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij]
  simp [replaceTwo,hxi,hxj,Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem singles_replace20 {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ) :
    singles (replaceTwo η i j 2 0) = ((singles η).erase i).erase j := by
  ext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij]
  simp [replaceTwo,hxj,hxi]

theorem singles_replace02 {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ) :
    singles (replaceTwo η i j 0 2) = ((singles η).erase i).erase j := by
  ext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij]
  simp [replaceTwo,hxj,hxi]

theorem doubles_replace20 {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ)
    (hj : η j≠2) :
    doubles (replaceTwo η i j 2 0) = insert i (doubles η) := by
  ext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo,hj,hij.symm]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij]
  simp [replaceTwo,hxj,hxi]

theorem doubles_replace02 {i j : Fin n} (hij : i≠j) (η : Fin n → ℕ)
    (hi : η i≠2) :
    doubles (replaceTwo η i j 0 2) = insert j (doubles η) := by
  ext x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hij,hi]
  simp [replaceTwo,hxj,hxi]

theorem matchingCoeff_high {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (k l : ℕ) (η : Fin n → ℕ) (h : η i=2 ∨ (η j≠1 ∧ η j≠2)) :
    matchingCoeff (w.trans (Equiv.swap i j)) k l η = matchingCoeff w k l η := by
  unfold matchingCoeff
  exact_mod_cast count_unchanged_absent_or_double hadj hasc (singles η) (doubles η) k l
      (by simpa using h)

theorem matchingCoeff_low {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (k l : ℕ) (η : Fin n → ℕ) (h : η j=2 ∨ (η i≠1 ∧ η i≠2))
    (hS : ¬ (η i=1 ∧ η j=1)) :
    matchingCoeff (w.trans (Equiv.swap i j)) k l η =
      matchingCoeff w k l (η ∘ Equiv.swap i j) := by
  have hs := count_after_swap hadj hasc (singles η) (doubles η) k l
    (by simpa using hS)
  rw [← singles_swap,← doubles_swap] at hs
  calc
    matchingCoeff (w.trans (Equiv.swap i j)) k l η =
      matchingCoeff (w.trans (Equiv.swap i j)) k l (η ∘ Equiv.swap i j) := by
        unfold matchingCoeff; exact_mod_cast hs
    _ = matchingCoeff w k l (η ∘ Equiv.swap i j) :=
      matchingCoeff_high hadj hasc k l _ (by simpa using h)

/-- The exact two-column matching character obeys the source isobaric
Demazure recurrence, by the adjacent local pair decomposition. -/
theorem matchingCoeff_step {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j)
    (k l : ℕ) (η : Fin n → ℕ) (hi : η i≤2) (hj : η j≤2) :
    matchingCoeff (w.trans (Equiv.swap i j)) k l η =
      demazureStep i j (matchingCoeff w k l) η := by
  have hij : i≠j := by
    intro he; subst j; omega
  have hi' : η i=0 ∨ η i=1 ∨ η i=2 := by omega
  have hj' : η j=0 ∨ η j=1 ∨ η j=2 := by omega
  rcases hi' with h0 | h1 | h2 <;> rcases hj' with h0' | h1' | h2'
  · simp only [demazureStep,h0,h0']
    exact matchingCoeff_high hadj hasc k l η (by omega)
  · simp only [demazureStep,h0,h1']
    have hs := replaceTwo_swap hij η
    rw [h0,h1'] at hs
    rw [hs]
    exact matchingCoeff_low hadj hasc k l η (by omega) (by omega)
  · simp only [demazureStep,h0,h2']
    have hs := replaceTwo_swap hij η
    rw [h0,h2'] at hs
    rw [hs]
    exact matchingCoeff_low hadj hasc k l η (by omega) (by omega)
  · simp only [demazureStep,h1,h0']
    have hs := replaceTwo_self hij η
    rw [h1,h0'] at hs
    rw [hs]
    exact matchingCoeff_high hadj hasc k l η (by omega)
  · simp only [demazureStep,h1,h1']
    have hm := count_middle hadj hasc (singles η) (doubles η) k l
      (by simp [h1]) (by simp [h1']) (by simp [h1]) (by simp [h1'])
    unfold matchingCoeff
    rw [singles_replace20 hij,singles_replace02 hij,
      doubles_replace20 hij η (by omega),doubles_replace02 hij η (by omega)]
    omega
  · simp only [demazureStep,h1,h2']
    have hs := replaceTwo_swap hij η
    rw [h1,h2'] at hs
    rw [hs]
    exact matchingCoeff_low hadj hasc k l η (by omega) (by omega)
  · simp only [demazureStep,h2,h0']
    have hs := replaceTwo_self hij η
    rw [h2,h0'] at hs
    rw [hs]
    exact matchingCoeff_high hadj hasc k l η (by omega)
  · simp only [demazureStep,h2,h1']
    have hs := replaceTwo_self hij η
    rw [h2,h1'] at hs
    rw [hs]
    exact matchingCoeff_high hadj hasc k l η (by omega)
  · simp only [demazureStep,h2,h2']
    exact matchingCoeff_high hadj hasc k l η (by omega)

end
end CapeZemel
