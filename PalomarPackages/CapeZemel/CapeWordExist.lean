module
public import CapeReduced
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WellFounded

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv
variable {n : ℕ}

theorem exists_adj_desc {w : Equiv.Perm (Fin n)} (hw : w≠Equiv.refl _) :
    ∃ i j : Fin n, j.val=i.val+1 ∧ w.symm j < w.symm i := by
  classical
  by_contra h
  have hmono : StrictMono w.symm := by
    cases n with
    | zero => intro a b hab; exact a.elim0
    | succ m =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rcases lt_or_gt_of_ne (show w.symm i.castSucc≠w.symm i.succ from fun he =>
        by have ht := congrArg Fin.val (w.symm.injective he); simp at ht) with hh|hh
      · exact hh
      · exact False.elim (h ⟨i.castSucc,i.succ,rfl,hh⟩)
  have hmonoW : StrictMono w := by
    intro a b hab
    by_contra hn
    have hle : w b≤w a := le_of_not_gt hn
    have hh := hmono.monotone hle
    simp at hh
    exact (not_le_of_gt hab) hh
  apply hw
  ext i
  exact le_antisymm (by simpa using hmono.id_le (w i)) (hmonoW.id_le i)

theorem reducedWord_exists (w : Equiv.Perm (Fin n)) :
    ∃ word : List (Fin n × Fin n), ReducedWord w word := by
  classical
  by_cases hw : w=Equiv.refl _
  · subst w
    refine ⟨[],rfl,?_,by simp⟩
    have h := inversionCount_word_le (n:=n) [] (by simp)
    simpa [wordPermutation,eq_comm] using h
  · obtain ⟨i,j,hadj,hdesc⟩ := exists_adj_desc hw
    let wp := w.trans (Equiv.swap i j)
    have hcount : inversionCount w = inversionCount wp+1 := inversionCount_desc hadj hdesc
    obtain ⟨word,hr⟩ := reducedWord_exists wp
    refine ⟨(i,j)::word,?_,?_,?_⟩
    · change (wordPermutation word).trans (Equiv.swap i j)=w
      rw [hr.1]
      ext x; simp [wp]
    · rw [List.length_cons,hr.2.1,←hcount]
    · intro ij hij
      rcases List.mem_cons.mp hij with rfl | h
      · exact hadj
      · exact hr.2.2 ij h
termination_by inversionCount w
decreasing_by
  dsimp [wp] at hcount
  omega

end
end CapeZemel
#print axioms CapeZemel.reducedWord_exists
