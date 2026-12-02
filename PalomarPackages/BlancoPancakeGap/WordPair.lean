module

public import WordBridge
public import ThinCut

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
variable {α:Type*} [DecidableEq α]
theorem idxOf_unique (w:List α) (d:α) (hcount:w.count d=1) (i:ℕ) (hi:i<w.length) (he:w[i]=d):
    w.idxOf d=i:=by
  induction w generalizing i with
  | nil=>simp at hi
  | cons a l ih=>
    cases i with
    | zero=>
      have ha:a=d:=he
      subst a
      simp
    | succ i=>
      have hi':i<l.length:=by simpa using hi
      have he':l[i]=d:=he
      by_cases ha:a=d
      · subst a
        simp at hcount
        have hm:d∈l:=he' ▸ List.getElem_mem hi'
        have hp:=List.count_pos_iff.mpr hm
        omega
      · simp [ha] at hcount ⊢
        exact ih hcount i hi' he'

omit [DecidableEq α] in
theorem flipL_perm (w:List α) (k:ℕ):(flipL k w).Perm w:=by
  unfold flipL
  have h:((w.take k).reverse++w.drop k).Perm (w.take k++w.drop k):=(List.reverse_perm _).append_right _
  rw[List.take_append_drop] at h
  exact h

omit [DecidableEq α] in
theorem flipL_length (w:List α) (k:ℕ):(flipL k w).length=w.length:=
  (flipL_perm w k).length_eq

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq α] in
theorem flipL_get_touched (w:List α) (k i:ℕ) (hk:k<w.length) (hi:i≤k):
    (flipL (k+1) w)[k-i]'(by rw[flipL_length];omega)=w[i]'(by omega):=by
  have hlen:((w.take (k+1)).reverse).length=k+1:=by simp[Nat.min_eq_left (by omega:k+1≤w.length)]
  have hj:k-i<((w.take (k+1)).reverse).length:=by omega
  change ((w.take (k+1)).reverse++w.drop (k+1))[k-i]'(by rw [List.length_append]; omega)=w[i]'(by omega)
  rw[List.getElem_append_left hj,List.getElem_reverse,List.getElem_take]
  congr 1
  simp only[List.length_take,Nat.min_eq_left (by omega:k+1≤w.length)]
  omega

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq α] in
theorem flipL_get_untouched (w:List α) (k i:ℕ) (hk:k<w.length) (hi:i<w.length) (hki:k < i):
    (flipL (k+1) w)[i]'(by rw[flipL_length];exact hi)=w[i]:=by
  have hlen:((w.take (k+1)).reverse).length=k+1:=by simp[Nat.min_eq_left (by omega:k+1≤w.length)]
  have hj:((w.take (k+1)).reverse).length ≤ i:=by omega
  have htotal : ((w.take (k+1)).reverse++w.drop (k+1)).length=w.length := by
    simpa [flipL] using flipL_length w (k+1)
  change ((w.take (k+1)).reverse++w.drop (k+1))[i]'(by rw [htotal]; exact hi)=w[i]
  rw[List.getElem_append_right hj,List.getElem_drop]
  congr 1
  omega

theorem idxOf_flip (w:List α) (d:α) (hcount:w.count d=1) (k:ℕ) (hk:k<w.length):
    (flipL (k+1) w).idxOf d=if w.idxOf d≤k then k-w.idxOf d else w.idxOf d:=by
  have hm:d∈w:=List.count_pos_iff.mp (by omega)
  have hi:=List.idxOf_lt_length_of_mem hm
  have he:=List.getElem_idxOf hi
  have hcount':(flipL (k+1) w).count d=1:=by rw[(flipL_perm w _).count_eq d,hcount]
  split_ifs with ht
  · apply idxOf_unique _ d hcount' _ (by rw[flipL_length];omega)
    rw[flipL_get_touched w k (w.idxOf d) hk ht]
    exact he
  · apply idxOf_unique _ d hcount' _ (by rw[flipL_length];omega)
    rw[flipL_get_untouched w k (w.idxOf d) hk hi (by omega)]
    exact he

end Pancake
