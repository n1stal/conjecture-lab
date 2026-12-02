module

public import PancakeSeven
public import PancakeSixSmall

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n:ℕ} [NeZero m]

/-- Source generating colors ±1 as a set; at m=2 they coincide and
there is one generator for each prefix length, otherwise two. -/
def sourceColors (m:ℕ):Finset (ZMod m):={1,-1}

def sourceFactor (m:ℕ):ℝ:=if m=2 then 1 else 2

def sourceFullLap (f:Deck m n→ℂ) (g:Deck m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (g.flip k e))

def sourceSchreierLap (f:SchreierState m n→ℂ) (g:SchreierState m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (schreierFlip k e g))

theorem sourceColors_distinct (hm:3≤m):(1:ZMod m)≠ -1:=by
  intro h
  have h2:(2:ZMod m)=0:=by linear_combination h
  have he:=congrArg ZMod.val h2
  change ((2:ℕ):ZMod m).val=(0:ZMod m).val at he
  rw[ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (by omega:2<m)] at he
  omega

theorem source_full_lap_scale (hm:2≤m) (f:Deck m n→ℂ) (g:Deck m n):
    sourceFullLap f g=(sourceFactor m:ℂ)*lap f g:=by
  unfold sourceFullLap sourceFactor lap
  rw[mul_sum]
  apply sum_congr rfl
  intro k hk
  by_cases h:m=2
  · subst m
    have he:sourceColors 2=({1}:Finset (ZMod 2)):=by decide
    rw[he,sum_singleton,ite_eq_left rfl]
    have hn:-(1:ZMod 2)=1:=by decide
    rw[hn]
    push_cast
    ring
  · rw[ite_eq_right h]
    unfold sourceColors
    rw[sum_insert (by simpa using sourceColors_distinct (by omega:3≤m)),sum_singleton]
    push_cast
    ring

theorem source_schreier_lap_scale (hm:2≤m) (f:SchreierState m n→ℂ) (g:SchreierState m n):
    sourceSchreierLap f g=(sourceFactor m:ℂ)*schreierLap f g:=by
  unfold sourceSchreierLap sourceFactor schreierLap
  rw[mul_sum]
  apply sum_congr rfl
  intro k hk
  by_cases h:m=2
  · subst m
    have he:sourceColors 2=({1}:Finset (ZMod 2)):=by decide
    rw[he,sum_singleton,ite_eq_left rfl]
    have hn:-(1:ZMod 2)=1:=by decide
    rw[hn]
    push_cast
    ring
  · rw[ite_eq_right h]
    unfold sourceColors
    rw[sum_insert (by simpa using sourceColors_distinct (by omega:3≤m)),sum_singleton]
    push_cast
    ring

def sourceFullGap (m n:ℕ) [NeZero m]:ℝ:=sourceFactor m*normalizedFullGap m n

def sourceSchreierGap (m n:ℕ) [NeZero m]:ℝ:=sourceFactor m*normalizedSchreierGap m n

theorem source_gap_eq_iff :
    sourceFullGap m n=sourceSchreierGap m n↔normalizedFullGap m n=normalizedSchreierGap m n:=by
  unfold sourceFullGap sourceSchreierGap
  constructor
  · intro h
    have hf:sourceFactor m≠0:=by unfold sourceFactor;split_ifs <;> norm_num
    exact mul_left_cancel₀ hf h
  · intro h
    rw[h]

theorem source_gap_lt_iff :
    sourceFullGap m n<sourceSchreierGap m n↔normalizedFullGap m n<normalizedSchreierGap m n:=by
  unfold sourceFullGap sourceSchreierGap
  have hp:0<sourceFactor m:=by unfold sourceFactor;split_ifs <;> norm_num
  constructor
  · intro h
    by_contra hn
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le) h
  · intro h
    exact mul_lt_mul_of_pos_left h hp

end
end Pancake
