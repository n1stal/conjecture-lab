module

public import PancakeBondEnergy

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators
open Finset Complex
noncomputable section
variable {n : ℕ}

/-- Gap between two distinct marked positions, with zero-based index. -/
def gapIndex (p q : Fin n) : Fin n :=
  ⟨max p.val q.val - min p.val q.val - 1, by
    have := p.isLt
    have := q.isLt
    omega⟩

def orient (p q : Fin n) : ℂ := if p.val<q.val then -1 else 1

def mixedVec (v : Fin n → ℂ) (p q : Fin n) : ℂ :=
  -v ((min p q).rev)+orient p q*v (gapIndex p q)

theorem root_one_two : root (1:ZMod 2)=(-1:ℂ) := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  have hsq : root (1:ZMod 2)*root (1:ZMod 2)=1 := by
    rw [←root_add,h11,root_zero]
  have hne : root (1:ZMod 2)≠1 := by
    intro h
    exact (by decide : (1:ZMod 2)≠0) ((root_eq_one_iff _).mp h)
  have hprod : (root (1:ZMod 2)-1)*(root (1:ZMod 2)+1)=0 := by
    linear_combination hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))

@[simp] theorem root_one_two_re : (root (1:ZMod 2)).re=-1 := by rw [root_one_two]; simp

theorem mixedVec_lt (v : Fin n → ℂ) (p q : Fin n) (hpq:p.val<q.val) :
    mixedVec v p q =
      -v p.rev-v ⟨q.val-p.val-1,by have:=q.isLt;omega⟩ := by
  have hle : p≤q := Nat.le_of_lt hpq
  have hg : gapIndex p q=⟨q.val-p.val-1,by have:=q.isLt;omega⟩ := by
    apply Fin.ext
    simp [gapIndex,Nat.max_eq_right (Nat.le_of_lt hpq),Nat.min_eq_left (Nat.le_of_lt hpq)]
  simp [mixedVec,min_eq_left hle,orient,hpq,hg,sub_eq_add_neg]

theorem mixedVec_gt (v : Fin n → ℂ) (p q : Fin n) (hpq:q.val<p.val) :
    mixedVec v p q =
      -v q.rev+v ⟨p.val-q.val-1,by have:=p.isLt;omega⟩ := by
  have hle : q≤p := Nat.le_of_lt hpq
  have hg : gapIndex p q=⟨p.val-q.val-1,by have:=p.isLt;omega⟩ := by
    apply Fin.ext
    simp [gapIndex,Nat.max_eq_left (Nat.le_of_lt hpq),Nat.min_eq_right (Nat.le_of_lt hpq)]
  simp [mixedVec,min_eq_right hle,orient,Nat.not_lt_of_ge (Nat.le_of_lt hpq),hg]

end
end Pancake
