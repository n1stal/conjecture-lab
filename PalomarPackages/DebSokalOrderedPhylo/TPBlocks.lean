module
public import TPBasic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
open Matrix BigOperators
namespace OrderedPhylo

lemma rowScale_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N)
    (c : ℕ → ℚ) (hc : ∀ i, 0 ≤ c i) : TPM (fun i j => c i * A i j) N := by
  intro r I J hI hJ hN
  rw [show Matrix.det (Matrix.of fun i j => (fun i j => c i * A i j) (I i) (J j)) =
    (∏ i, c (I i)) * Matrix.det (Matrix.of fun i j => A (I i) (J j)) from
      Matrix.det_mul_column (fun i => c (I i)) (Matrix.of fun i j => A (I i) (J j))]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hc (I i)) (hA r I J hI hJ hN)

lemma colScale_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N)
    (c : ℕ → ℚ) (hc : ∀ j, 0 ≤ c j) : TPM (fun i j => c j * A i j) N := by
  intro r I J hI hJ hN
  rw [show Matrix.det (Matrix.of fun i j => (fun i j => c j * A i j) (I i) (J j)) =
    (∏ j, c (J j)) * Matrix.det (Matrix.of fun i j => A (I i) (J j)) from
      Matrix.det_mul_row (fun j => c (J j)) (Matrix.of fun i j => A (I i) (J j))]
  exact mul_nonneg (Finset.prod_nonneg fun j _ => hc (J j)) (hA r I J hI hJ hN)

lemma monotoneRows_tp {A : ℕ → ℕ → ℚ} {N M : ℕ} (hA : TPM A N)
    (f : ℕ → ℕ) (hf : Monotone f) (hb : ∀ i, i≤M → f i≤N) :
    TPM (fun i j => A (f i) j) M := by
  intro r I J hI hJ hN
  exact tp_weak_rows hA r (f ∘ I) J (hf.comp hI.monotone) hJ (fun i => hb _ (hN i))

def block (A : ℕ → ℕ → ℚ) (c : ℚ) : ℕ → ℕ → ℚ
  | 0,0 => c
  | 0,_+1 => 0
  | _+1,0 => 0
  | i+1,j+1 => A i j

lemma block_of_pos (A : ℕ → ℕ → ℚ) (c : ℚ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    block A c i j = A (i-1) (j-1) := by
  cases i <;> cases j <;> simp_all [block]

lemma block_tp {A : ℕ → ℕ → ℚ} {N : ℕ} (hA : TPM A N) {c : ℚ} (hc : 0 ≤ c) :
    TPM (block A c) (N+1) := by
  intro r I J hI hJ hN
  cases r with
  | zero => simp
  | succ r =>
    let M : Matrix (Fin (r+1)) (Fin (r+1)) ℚ := Matrix.of fun i j => block A c (I i) (J j)
    change 0 ≤ M.det
    by_cases hi : I 0=0 <;> by_cases hj : J 0=0
    · let I' : Fin r → ℕ := fun i => I i.succ-1
      let J' : Fin r → ℕ := fun i => J i.succ-1
      have hip : ∀ i : Fin r, 0 < I i.succ := by
        intro i; have := hI (show (0:Fin (r+1)) < i.succ by simp); omega
      have hjp : ∀ i : Fin r, 0 < J i.succ := by
        intro i; have := hJ (show (0:Fin (r+1)) < i.succ by simp); omega
      have his : StrictMono I' := by
        intro a b hab; have H := hI (Fin.succ_lt_succ_iff.mpr hab); dsimp [I']; have := hip a; omega
      have hjs : StrictMono J' := by
        intro a b hab; have H := hJ (Fin.succ_lt_succ_iff.mpr hab); dsimp [J']; have := hjp a; omega
      have hib : ∀ i, I' i≤N := by intro i; have := hN i.succ; dsimp [I']; omega
      have he : M.submatrix Fin.succ (0:Fin (r+1)).succAbove = Matrix.of (fun i j => A (I' i) (J' j)) := by
        ext i j; simp [M, I', J', block_of_pos A c (hip i) (hjp j)]
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, he]
        have hM : M 0 0 = c := by simp [M, hi, hj, block]
        rw [hM]; exact mul_nonneg hc (hA r I' J' his hjs hib)
      · intro j _ hne
        have H := hJ (show (0:Fin (r+1)) < j from lt_of_le_of_ne (Fin.zero_le j) hne.symm)
        have hp : 0 < J j := by omega
        have hz : M 0 j=0 := by
          dsimp [M]; simp only [hi]
          cases h : J j <;> simp_all [block]
        rw [hz, mul_zero, zero_mul]
      · simp
    · have hrow : ∀ j, M 0 j = 0 := by
        intro j; have H := hJ.monotone (Fin.zero_le j); have hp : 0 < J j := by omega
        dsimp [M]; simp only [hi]; cases h : J j <;> simp_all [block]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow]
    · have hcol : ∀ i, M i 0 = 0 := by
        intro i; have H := hI.monotone (Fin.zero_le i); have hp : 0 < I i := by omega
        dsimp [M]; simp only [hj]; cases h : I i <;> simp_all [block]
      rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol]
    · let I' : Fin (r+1) → ℕ := fun i => I i-1
      let J' : Fin (r+1) → ℕ := fun i => J i-1
      have hip : ∀ i : Fin (r+1), 0 < I i := by
        intro i; have := hI.monotone (Fin.zero_le i); omega
      have hjp : ∀ i : Fin (r+1), 0 < J i := by
        intro i; have := hJ.monotone (Fin.zero_le i); omega
      have his : StrictMono I' := by
        intro a b hab; have H := hI hab; dsimp [I']; have := hip a; omega
      have hjs : StrictMono J' := by
        intro a b hab; have H := hJ hab; dsimp [J']; have := hjp a; omega
      have hib : ∀ i, I' i≤N := by intro i; have := hN i; dsimp [I']; omega
      have he : M = Matrix.of (fun i j => A (I' i) (J' j)) := by
        ext i j; simp [M, I', J', block_of_pos A c (hip i) (hjp j)]
      rw [he]; exact hA (r+1) I' J' his hjs hib

end OrderedPhylo
