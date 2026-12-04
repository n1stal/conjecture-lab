module

public import KotlovWords

@[expose] public section

/-! Componentwise no-leakage follows from the exact signed norm identity.
The proof does not assume that cancellation across deleted vertices is
impossible. It proves the absence of component leakage. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
open scoped BigOperators
namespace KotlovOrientation
variable {n k : ℕ}

theorem energy_split (C : Finset (Vertex n)) (w : Vec ℚ n) :
    energy w = energy (cut C w) + energy (cut Cᶜ w) := by
  unfold energy dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ C <;> simp [cut,hx]

theorem energy_nonneg (w : Vec ℚ n) : 0 ≤ energy w := by
  unfold energy dot
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem energy_cut_le (C : Finset (Vertex n)) (w : Vec ℚ n) :
    energy (cut C w) ≤ energy w := by
  rw [energy_split C w]
  linarith [energy_nonneg (cut Cᶜ w)]

theorem energy_zero_iff (w : Vec ℚ n) : energy w = 0 ↔ w = 0 := by
  constructor
  · intro hz
    funext x
    have hle : w x * w x ≤ energy w :=
      Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (mem_univ x)
    change w x = 0
    rw [hz] at hle
    by_contra hne
    exact (not_le_of_gt (mul_self_pos.mpr hne)) hle
  · rintro rfl
    simp [energy,dot]

theorem support_of_energy_cut_eq (C : Finset (Vertex n)) (w : Vec ℚ n)
    (h : energy (cut C w) = energy w) : Supported C w := by
  have hz : energy (cut Cᶜ w) = 0 := by linarith [energy_split C w]
  have hz' := (energy_zero_iff _).mp hz
  intro x hx
  have hval := congrFun hz' x
  simpa [cut,hx] using hval

theorem cut_compl_eq_diff {G C : Finset (Vertex n)} {w : Vec ℚ n}
    (hw : Supported G w) : cut Cᶜ w = cut (G\C) w := by
  funext x
  by_cases hxG : x∈G
  · by_cases hxC : x∈C <;> simp [cut,hxG,hxC]
  · simp [cut,hxG,hw x hxG]

/-- On each actual component, local action from a supported vector only
depends on its restriction to that component. -/
theorem local_inside (G : Finset (Vertex n)) (a : Vertex n)
    (v : Fin n→ℚ) (z : Vec ℚ n) (hz : Supported G z) :
    cut (component G a) (weighted ℚ v z) =
      cut (component G a) (weighted ℚ v (cut (component G a) z)) := by
  funext x
  by_cases hx : x∈component G a
  · simp only [cut,hx,ite_eq_left,weighted,shift]
    apply Finset.sum_congr rfl
    intro i _
    have hh : cut (component G a) z (flip x i) = z (flip x i) := by
      by_cases hy : flip x i ∈ G
      · simp [cut,component_flip hx i hy]
      · have hnot : flip x i ∉ component G a := fun hh => hy (component_subset G a hh)
        simp [cut,hnot,hz _ hy]
    simp only [cut] at hh
    rw [hh]
  · simp [cut,hx]

theorem local_outside (G : Finset (Vertex n)) (a : Vertex n)
    (v : Fin n→ℚ) (z : Vec ℚ n) :
    cut (G\component G a) (weighted ℚ v z) =
      cut (G\component G a) (weighted ℚ v (cut (component G a)ᶜ z)) := by
  funext x
  by_cases hx : x∈G\component G a
  · have hxG := (mem_sdiff.mp hx).1
    have hxC := (mem_sdiff.mp hx).2
    simp only [cut,hx,ite_eq_left,weighted,shift]
    apply Finset.sum_congr rfl
    intro i _
    have hnot : flip x i ∉ component G a := by
      intro hh
      have hback := component_flip hh i (by simpa using hxG)
      exact hxC (by simpa using hback)
    simp [cut,hnot]
  · simp [cut,hx]

theorem confine (G : Finset (Vertex n)) (a : Vertex n)
    (v : Fin n→ℚ) (z : Vec ℚ n)
    (hz : Supported G z) (hHz : Supported G (weighted ℚ v z)) :
    weighted ℚ v (cut (component G a) z) =
      cut (component G a) (weighted ℚ v z) := by
  let C := component G a
  let zC := cut C z
  let zR := cut Cᶜ z
  have hA : cut C (weighted ℚ v z) = cut C (weighted ℚ v zC) :=
    local_inside G a v z hz
  have hB : cut (G\C) (weighted ℚ v z) =
      cut (G\C) (weighted ℚ v zR) :=
    local_outside G a v z
  have hs : energy (weighted ℚ v z) =
      energy (cut C (weighted ℚ v zC)) +
      energy (cut (G\C) (weighted ℚ v zR)) := by
    rw [energy_split C (weighted ℚ v z),cut_compl_eq_diff hHz,hA,hB]
  have ht : energy (weighted ℚ v z) =
      energy (weighted ℚ v zC) + energy (weighted ℚ v zR) := by
    rw [weighted_energy,weighted_energy,weighted_energy,← mul_add,
      ← energy_split C z]
  have hleA := energy_cut_le C (weighted ℚ v zC)
  have hleB := energy_cut_le (G\C) (weighted ℚ v zR)
  have hEq : energy (cut C (weighted ℚ v zC)) = energy (weighted ℚ v zC) := by
    linarith
  have hsup := support_of_energy_cut_eq C _ hEq
  change weighted ℚ v zC = cut C (weighted ℚ v z)
  rw [hA,cut_eq_of_supported hsup]

/-- All sorted suffix words are among the originally monitored subsets. -/
theorem wordList_confine (G : Finset (Vertex n)) (a : Vertex n)
    (v : Fin k→Fin n→ℚ) (w : Vec ℚ n)
    (hall : ∀ I : Finset (Fin k), Supported G (word ℚ v I w))
    (l : List (Fin k)) (hn : l.Nodup) (hs : l.Pairwise (·≤·)) :
    wordList ℚ v l (cut (component G a) w) =
      cut (component G a) (wordList ℚ v l w) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hnt := (List.nodup_cons.mp hn).2
    have hst := (List.pairwise_cons.mp hs).2
    have hz : Supported G (wordList ℚ v l w) := by
      rw [← word_of_sorted ℚ v l hnt hst]
      exact hall _
    have hz' : Supported G (weighted ℚ (v j) (wordList ℚ v l w)) := by
      rw [← wordList_cons,← word_of_sorted ℚ v (j::l) hn hs]
      exact hall _
    rw [wordList_cons,wordList_cons,ih hnt hst]
    exact confine G a (v j) (wordList ℚ v l w) hz hz'

theorem word_confine (G : Finset (Vertex n)) (a : Vertex n)
    (v : Fin k→Fin n→ℚ) (w : Vec ℚ n)
    (hall : ∀ I : Finset (Fin k), Supported G (word ℚ v I w))
    (I : Finset (Fin k)) :
    word ℚ v I (cut (component G a) w) =
      cut (component G a) (word ℚ v I w) :=
  wordList_confine G a v w hall _ (Finset.sort_nodup _ _)
    (Finset.pairwise_sort _ _)

end KotlovOrientation
