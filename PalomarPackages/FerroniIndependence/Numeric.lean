module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace FerroniIndependence

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => fastChoose n k * (n-k) / (k+1)

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_left _ (by omega)

def ch (n k : ℕ) : ℤ := fastChoose n k

def correction3 (j : ℕ) : ℤ :=
  if j = 0 then 0 else
    (if j ≤ 1 then ch 1 j * ch 1163 (j-1) else 0)
   +(if j ≤ 2 then ch 2 j * ch 1162 (j-1) else 0)
   +(if j ≤ 3 then ch 3 j * ch 1161 (j-1) else 0)

def hcoeff (j : ℕ) : ℤ :=
  ch 564 j * ch 601 j + ch 563 j * (if j = 0 then 0 else ch 601 (j-1)) +
    ch 562 j * (if j = 0 then 0 else ch 602 (j-1)) - correction3 j

def coeffs : List ℤ := (List.range 565).map (fun k => hcoeff (564-k) * (318096:ℤ)^(564-k))

def triple (x : ℤ) : List ℤ → ℤ × ℤ × ℤ
  | [] => (0,0,0)
  | a::as => let t := triple x as
     (a+x*t.1, t.1+x*t.2.1, 2*t.2.1+x*t.2.2)

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem laguerre_certificate :
  (triple (-481) coeffs).2.1^2 < (triple (-481) coeffs).1*(triple (-481) coeffs).2.2 := by
  decide

set_option maxRecDepth 100000 in
theorem hcoeff_top_ne_zero : hcoeff 564 ≠ 0 := by decide

end FerroniIndependence
