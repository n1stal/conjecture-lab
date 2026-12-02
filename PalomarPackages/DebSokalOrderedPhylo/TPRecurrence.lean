module
public import TPBlocks
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
open Matrix BigOperators
namespace OrderedPhylo

lemma tp_base {A : ℕ → ℕ → ℚ} (h : ∀ j, 0 ≤ A 0 j) : TPM A 0 := by
  intro r I J hi hj hb
  cases r with
  | zero => simp
  | succ r =>
    cases r with
    | zero =>
      have he : I 0 = 0 := by have := hb 0; omega
      simpa [Matrix.det_fin_one, he] using h (J 0)
    | succ r =>
      exfalso
      have h01 : (0:Fin (r+2)) < 1 := by simp
      have := hi h01
      have := hb 0
      have := hb 1
      omega

lemma cumul_succ (A : ℕ → ℕ → ℚ) (i j : ℕ) :
    cumul A (i+1) j = cumul A i j + A (i+1) j := by
  unfold cumul
  rw [Finset.sum_range_succ]

lemma tp_matching (A : ℕ → ℕ → ℚ) (w : ℕ → ℚ) (hw : ∀ i, 0≤w i)
    (h0 : ∀ j, A 0 j = if j=0 then 1 else 0)
    (h1 : ∀ i, A i 0=1)
    (hrec : ∀ i j, A (i+1) (j+1)=A i (j+1)+w (i+1)*A (i-1) j) : TP A := by
  have hEq : A = cumul (block (fun i j => w (i+1)* A (i-1) j) 1) := by
    funext i j
    induction i with
    | zero =>
      cases j <;> simp [cumul, block, h0]
    | succ i ih =>
      rw [cumul_succ, ← ih]
      cases j with
      | zero => simp [block,h1]
      | succ j => exact hrec i j
  intro N
  induction N with
  | zero => apply tp_base; intro j; simp [h0]; split <;> norm_num
  | succ N ih =>
    have hR : TPM (fun i j => A (i-1) j) N := monotoneRows_tp ih (fun i => i-1)
      (fun _ _ h => Nat.sub_le_sub_right h 1) (fun i hi => by omega)
    have hB := rowScale_tp hR (fun i => w (i+1)) (fun i => hw (i+1))
    have hC := cumul_tp (block_tp hB (by norm_num : (0:ℚ)≤1))
    rwa [← hEq] at hC

def B (n k : ℕ) : ℚ := Nat.choose (n+k) (2*k)
def E (n k : ℕ) : ℚ := Nat.choose (n+k+1) (2*k+1)

lemma E_cumul : E = cumul B := by
  funext n k
  induction n with
  | zero =>
    cases k with
    | zero => norm_num [E,B,cumul]
    | succ k =>
      have h1 : Nat.choose (k+1+1) (2*(k+1)+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose (k+1) (2*(k+1))=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [E,B,cumul,h1,h2]
  | succ n ih =>
    rw [cumul_succ, ← ih]
    simp only [E,B]
    rw [show n+1+k+1=(n+k+1)+1 by omega,Nat.choose_succ_succ]
    rw [show n+1+k=n+k+1 by omega]
    push_cast; ring

lemma B_cumul : B = cumul (block E 1) := by
  funext n k
  induction n with
  | zero =>
    cases k with
    | zero => norm_num [B,cumul,block]
    | succ k =>
      have h : Nat.choose (k+1) (2*(k+1))=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [B,cumul,block,h]
  | succ n ih =>
    rw [cumul_succ, ← ih]
    cases k with
    | zero => simp [B,block]
    | succ k =>
      simp only [B,block,E]
      rw [show n+1+(k+1)=(n+k+1)+1 by omega, show 2*(k+1)=(2*k+1)+1 by omega, Nat.choose_succ_succ]
      rw [show n+(k+1)=n+k+1 by omega, show 2*k+1+1=2*(k+1) by omega]
      simp only [Nat.succ_eq_add_one]; push_cast; ring

lemma B_tp : TP B := by
  intro N
  induction N with
  | zero => apply tp_base; intro j; simp [B]
  | succ N ih =>
    have hE := cumul_tp ih
    rw [← E_cumul] at hE
    have hC := cumul_tp (block_tp hE (by norm_num : (0:ℚ)≤1))
    rwa [← B_cumul] at hC

end OrderedPhylo
