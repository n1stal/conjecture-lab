module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Ring.Int
@[expose] public section

namespace AllPartialPR
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

/-- Six possible behavior-relevant deterministic local wirings of one PR box.
    0,1 are the two constant outputs; 2,3,4,5 query input bit 0,0,1,1
    and use the two invertible maps of the returned bit. True is outcome +. -/
abbrev Wire := Fin 6

def input (w : Wire) : Bool := decide (4 ≤ w.val)
def output (w : Wire) (u : Bool) : Bool :=
  if w.val = 0 then false
  else if w.val = 1 then true
  else if w.val % 2 = 0 then !u else u

def flip (w : Wire) : Wire :=
  if w.val = 0 then 1 else if w.val = 1 then 0
  else if w.val = 2 then 3 else if w.val = 3 then 2
  else if w.val = 4 then 5 else 4

def count (a b : Wire) (x y : Bool) : ℕ :=
  (if output a false = x ∧ output b (false ^^ (input a && input b)) = y then 1 else 0) +
  (if output a true = x ∧ output b (true ^^ (input a && input b)) = y then 1 else 0)

def plusCount (w : Wire) : ℕ :=
  if w.val = 0 then 0 else if w.val = 1 then 2 else 1

def badCount (a b : Wire) := count a b true false
def neqCount (a b : Wire) := count a b true false + count a b false true

theorem plus_le_two (w : Wire) : plusCount w ≤ 2 := by
  fin_cases w <;> decide

theorem plus_flip (w : Wire) : plusCount (flip w) = 2 - plusCount w := by
  fin_cases w <;> decide

theorem flip_invol (w : Wire) : flip (flip w) = w := by
  fin_cases w <;> decide

theorem count_swap (a b : Wire) (x y : Bool) :
    count a b x y = count b a y x := by
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> decide

theorem count_flip_left (a b : Wire) (x y : Bool) :
    count (flip a) b x y = count a b (!x) y := by
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> decide

theorem count_flip_right (a b : Wire) (x y : Bool) :
    count a (flip b) x y = count a b x (!y) := by
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> decide

theorem count_first_minus (a b : Wire) :
    count a b false true + count a b false false = 2 - plusCount a := by
  fin_cases a <;> fin_cases b <;> decide

theorem count_second_minus (a b : Wire) :
    count a b true false + count a b false false = 2 - plusCount b := by
  fin_cases a <;> fin_cases b <;> decide

theorem bad_zero_le (a b : Wire) :
    badCount a b = 0 → plusCount a ≤ plusCount b := by
  fin_cases a <;> fin_cases b <;> decide

theorem neq_zero_eq (a b : Wire) :
    neqCount a b = 0 → plusCount a = plusCount b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The positive-correlation graph on the four active types of each party. -/
def cycleCode (alice : Bool) (w : Wire) : ℤ :=
  if alice then
    if w.val = 2 then 0 else if w.val = 3 then 4
    else if w.val = 4 then 2 else 6
  else
    if w.val = 2 then 1 else if w.val = 3 then 5
    else if w.val = 4 then 7 else 3

def Adj8 (x y : ℤ) : Prop := (y-x) % 8 = 1 ∨ (y-x) % 8 = 7

theorem cycle_flip (alice : Bool) (w : Wire) :
    plusCount w = 1 →
      (cycleCode alice (flip w) - cycleCode alice w - 4) % 8 = 0 := by
  cases alice <;> fin_cases w <;> decide

theorem active_bad_adj (alice : Bool) (a b : Wire) :
    plusCount a = 1 → plusCount b = 1 → badCount a b = 0 →
      Adj8 (cycleCode alice a) (cycleCode (!alice) b) := by
  unfold Adj8
  cases alice <;> fin_cases a <;> fin_cases b <;> decide

theorem active_neq_adj (alice : Bool) (a b : Wire) :
    plusCount a = 1 → plusCount b = 1 → neqCount a b = 0 →
      Adj8 (cycleCode alice a) (cycleCode (!alice) b) := by
  unfold Adj8
  cases alice <;> fin_cases a <;> fin_cases b <;> decide

#print axioms active_bad_adj
end AllPartialPR
