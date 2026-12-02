module
public import OscModel
public import Mathlib.Data.List.OfFn
@[expose] public section
namespace Oscillation
set_option maxHeartbeats 2000000

/-- Swap the adjacent pairs of a path having first endpoint parity p. -/
def key (n p i : ℕ) : ℕ :=
  if i%2=p ∧ i+1<n then i+1
  else if 0<i ∧ (i-1)%2=p then i-1 else i

def comp (j i : ℕ) : ℕ := if j<i then i-1 else i

theorem key_lt {n p i:ℕ} (hi:i<n) : key n p i<n := by
  unfold key; split_ifs <;> omega

theorem key_inv {n p i:ℕ} (hp:p<2) (hi:i<n) :
    key n p (key n p i)=i := by
  unfold key
  split_ifs <;> omega

theorem key_ne {n p i j:ℕ} (hp:p<2) (hi:i<n) (hj:j<n) (hij:i≠j) :
    key n p i≠key n p j := by
  intro h
  apply hij
  calc
    i=key n p (key n p i) := (key_inv hp hi).symm
    _=key n p (key n p j) := by rw [h]
    _=j := key_inv hp hj

theorem key_left {n p i j:ℕ} (hp:p<2) (hij:i<j) (hj:j<n) :
    comp (key n p j) (key n p i)=key j p i := by
  unfold comp key
  split_ifs <;> omega

theorem key_right {n p i j:ℕ} (hp:p<2) (hji:j<i) (hi:i<n) :
    comp (key n p j) (key n p i)=j+key (n-j-1) ((p+j+1)%2) (i-j-1) := by
  unfold comp key
  split_ifs <;> omega

/-- The two alternating path orders, interpreted as an ordinary rank permutation. -/
def piece (n p : ℕ) : Perm :=
  List.ofFn (fun i : Fin n => key n ((p+1)%2) (key n p i.val))

theorem piece_length (n p:ℕ) : (piece n p).length=n := by simp [piece]

theorem piece_at {n p i:ℕ} (hi:i<n) :
    (piece n p)[i]! = key n ((p+1)%2) (key n p i) := by
  rw [getElem!_pos]
  · simp [piece]
  · simpa [piece_length] using hi

theorem W13_actual : piece 13 0 = [2,0,4,1,6,3,8,5,10,7,12,9,11] := by decide
theorem W16_actual : piece 16 0 = [2,0,4,1,6,3,8,5,10,7,12,9,14,11,15,13] := by decide

#print axioms key_left
#print axioms key_right
end Oscillation
