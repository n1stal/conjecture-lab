module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
@[expose] public section
open Matrix BigOperators
namespace OrderedPhylo

def TPM (A : ℕ → ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r → ℕ), StrictMono I → StrictMono J →
    (∀ i, I i ≤ N) → 0 ≤ Matrix.det (Matrix.of fun i j => A (I i) (J j))

def TP (A : ℕ → ℕ → ℚ) : Prop := ∀ N, TPM A N

lemma tp_weak_rows {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N)
    (r : ℕ) (I J : Fin r → ℕ) (hI : Monotone I) (hJ : StrictMono J)
    (hbound : ∀ i, I i ≤ N) :
    0 ≤ Matrix.det (Matrix.of fun i j => A (I i) (J j)) := by
  by_cases hs : StrictMono I
  · exact hA r I J hs hJ hbound
  · unfold StrictMono at hs
    push Not at hs
    obtain ⟨i,j,hij,hji⟩ := hs
    have he : I i = I j := le_antisymm (hI hij.le) hji
    rw [Matrix.det_zero_of_row_eq hij.ne (by ext k; simp [he])]

def rowAdd (A : ℕ → ℕ → ℚ) (n : ℕ) : ℕ → ℕ → ℚ :=
  fun i j => if i=n+1 then A i j + A n j else A i j

lemma rowAdd_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N)
    (n : ℕ) : TPM (rowAdd A n) N := by
  intro r I J hI hJ hN
  by_cases h : ∃ i, I i = n+1
  · obtain ⟨i,hi⟩ := h
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun a b => A (I a) (J b)
    let V : Fin r → ℚ := fun b => A n (J b)
    have hEq : (Matrix.of fun a b => rowAdd A n (I a) (J b)) =
        M.updateRow i (M i + V) := by
      ext a b
      by_cases ha : a=i
      · subst a; simp [rowAdd, hi, M, V]
      · have hne : I a ≠ n+1 := fun he => ha (hI.injective (he.trans hi.symm))
        simp [rowAdd, hne, Matrix.updateRow_ne ha, M, V]
    rw [hEq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    apply add_nonneg (hA r I J hI hJ hN)
    let I' : Fin r → ℕ := Function.update I i n
    have hI' : Monotone I' := by
      intro a b hab
      by_cases ha : a=i <;> by_cases hb : b=i
      · subst a; subst b; rfl
      · subst a
        have hab' : i < b := lt_of_le_of_ne hab (Ne.symm hb)
        have H := hI hab'
        simp [I', Function.update_of_ne hb, hi] at *
        omega
      · subst b
        have hab' : a < i := lt_of_le_of_ne hab ha
        have H := hI hab'
        simp [I', Function.update_of_ne ha, hi] at *
        omega
      · simp [I', Function.update_of_ne ha, Function.update_of_ne hb]
        exact hI.monotone hab
    have hN' : ∀ a, I' a ≤ N := by
      intro a; by_cases ha : a=i
      · subst a; have := hN i; simp [hi] at this; simp [I']; omega
      · simpa [I', Function.update_of_ne ha] using hN a
    have hEq' : M.updateRow i V = Matrix.of (fun a b => A (I' a) (J b)) := by
      ext a b; by_cases ha : a=i
      · subst a; simp [I', V]
      · simp [M, V, I', Matrix.updateRow_ne ha, Function.update_of_ne ha]
    rw [hEq']; exact tp_weak_rows hA r I' J hI' hJ hN'
  · have hEq : (Matrix.of fun a b => rowAdd A n (I a) (J b)) =
       Matrix.of (fun a b => A (I a) (J b)) := by
      ext a b; simp [rowAdd, show I a ≠ n+1 from fun he => h ⟨a,he⟩]
    rw [hEq]; exact hA r I J hI hJ hN

def cumulPartial (A : ℕ → ℕ → ℚ) (m : ℕ) : ℕ → ℕ → ℚ :=
  fun i j => if i ≤ m then ∑ k ∈ Finset.range (i+1), A k j else A i j

def cumul (A : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  fun i j => ∑ k ∈ Finset.range (i+1), A k j

lemma cumulPartial_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N) (m : ℕ) :
    TPM (cumulPartial A m) N := by
  induction m with
  | zero =>
    have he : cumulPartial A 0 = A := by
      funext i j; cases i <;> simp [cumulPartial]
    rw [he]; exact hA
  | succ m ih =>
    have he : cumulPartial A (m+1) = rowAdd (cumulPartial A m) m := by
      funext i j
      by_cases h : i=m+1
      · subst i
        rw [cumulPartial, rowAdd, ite_eq_left rfl, ite_eq_left (by omega)]
        simp only [cumulPartial, ite_eq_right (by omega : ¬m+1≤m), ite_eq_left (le_refl m)]
        rw [Finset.sum_range_succ]; ring
      · have hiff : i≤m+1 ↔ i≤m := by omega
        simp [cumulPartial, rowAdd, h, hiff]
    rw [he]; exact rowAdd_tp ih m

lemma cumul_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N) : TPM (cumul A) N := by
  intro r I J hI hJ hN
  have he : Matrix.of (fun i j => cumul A (I i) (J j)) =
      Matrix.of (fun i j => cumulPartial A N (I i) (J j)) := by
    ext i j; simp [cumul, cumulPartial, hN i]
  rw [he]; exact cumulPartial_tp hA N r I J hI hJ hN

end OrderedPhylo
