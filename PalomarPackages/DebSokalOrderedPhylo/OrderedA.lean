module
public import TPRecurrence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace OrderedPhylo

def D : ℕ → ℕ → ℚ
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 0
  | n+1,k+1 => ((n+k+2).factorial:ℚ) / ((k+1).factorial:ℚ) * (n.choose k:ℚ)

def Drev (n k : ℕ) : ℚ := if k ≤ n then D n (n-k) else 0

lemma ratChoose (n k:ℕ) (hk:k≤n) : (n.choose k:ℚ) =
    (n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)) := by
  have H := congrArg (fun a:ℕ => (a:ℚ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at H
  have h1 : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((n-k).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  field_simp [h1,h2]
  simpa [mul_assoc] using H

def Co (k : ℕ) : ℚ := ((2*(k+1)).factorial:ℚ)/(((k+1).factorial:ℚ)*(k.factorial:ℚ))
lemma Co_nonneg (k:ℕ) : 0≤Co k := by unfold Co; positivity

def Bshift (n k:ℕ) : ℚ := B (n+1) (k+1)
lemma Bshift_tp : TP Bshift := by
  intro N s I J hI hJ hN
  exact B_tp (N+1) s (fun i => I i+1) (fun j => J j+1)
    (fun _ _ h => Nat.add_lt_add_right (hI h) 1) (fun _ _ h => Nat.add_lt_add_right (hJ h) 1)
    (fun i => Nat.add_le_add_right (hN i) 1)

lemma D_eq : D = block (fun n k => (n.factorial:ℚ)*(Co k*Bshift n k)) 1 := by
  funext n k
  cases n <;> cases k <;> simp only [D,block]
  rename_i n k
  by_cases h : k≤n
  · unfold Co Bshift B
    rw [ratChoose n k h, ratChoose (n+1+(k+1)) (2*(k+1)) (by omega)]
    rw [show n+1+(k+1)=n+k+2 by omega, show n+k+2-2*(k+1)=n-k by omega]
    have h1 : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2 : ((n-k).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
    have h3 : ((k+1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
    have h4 : ((2*(k+1)).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*(k+1))
    field_simp [h1,h2,h3,h4]
  · have h0 : n.choose k=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : (n+1+(k+1)).choose (2*(k+1))=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [Bshift,B,h0,h1]

/-- Deb–Sokal Conjecture 4.17(a). -/
theorem ordered_triangle_tp_proof : TP D := by
  intro N
  cases N with
  | zero => apply tp_base; intro j; cases j <;> norm_num [D]
  | succ N =>
    have hB := colScale_tp (Bshift_tp N) Co Co_nonneg
    have hC := rowScale_tp hB (fun n => (n.factorial:ℚ)) (fun n => by positivity)
    have hD := block_tp hC (by norm_num : (0:ℚ) ≤ 1)
    rwa [← D_eq] at hD
#print axioms ordered_triangle_tp_proof
end OrderedPhylo
