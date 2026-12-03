import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Exact counterexample to Bao–Dong–Ou–Yao, arXiv:2311.14321v2,
Theorem 3.2 Case 1 and Eq. (10), at p=2, q=8.

For a positive semidefinite complex matrix A the q-th power of its normalized
Schatten q-norm is the normalized trace of A^q (q a natural number). The source's
universal claim in particular implies the inequality below for all PSD X and
these allowed exponents. We use the full n-qubit space, and implement normalized
partial trace embedded back with identity on the erased coordinates, which
leaves the normalized trace moments unchanged. -/

open scoped BigOperators ComplexOrder
open Matrix

namespace ErasureHC

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- Actual normalized partial trace over S, embedded with identity on S.
The sum over full strings averages each erased-coordinate string uniformly,
since each such string has exactly the same number of extensions. -/
noncomputable def eraseAvg {n : ℕ} (S : Finset (Fin n)) (X : Op n) : Op n := by
  classical
  exact fun u v =>
    if ∀ i ∈ S, u i = v i then
      (2 : ℂ)⁻¹ ^ n * ∑ z : Bits n,
        X (fun i => if i ∈ S then z i else u i) (fun i => if i ∈ S then z i else v i)
    else 0

/-- Normalized trace of a power: the exact raised Schatten norm on PSD matrices. -/
noncomputable def moment {n : ℕ} (k : ℕ) (X : Op n) : ℝ :=
  (Matrix.trace (X ^ k)).re / (2 : ℝ)^n

/-- Left-hand side of Eq. (10), raised to the eighth power, at p=2,q=8. -/
noncomputable def lhs8 {n : ℕ} (ε : ℝ) (X : Op n) : ℝ :=
  ∑ S : Finset (Fin n), (1-ε)^(n-S.card) * ε^S.card * moment 8 (eraseAvg S X)

/-- Right-hand side of Eq. (10), raised to the eighth power, at p=2,q=8. -/
noncomputable def rhs8 {n : ℕ} (X : Op n) : ℝ := (moment 2 X)^4

lemma bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

lemma erase_none {n : ℕ} (X : Op n) : eraseAvg ∅ X = X := by
  classical
  ext u v
  simp [eraseAvg, nsmul_eq_mul, Nat.cast_pow]

lemma erase_all {n : ℕ} (X : Op n) : eraseAvg Finset.univ X =
    Matrix.diagonal (fun _ : Bits n => (2 : ℂ)⁻¹ ^ n * Matrix.trace X) := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp [eraseAvg, Matrix.trace]
  · have hn : ¬ ∀ i : Fin n, u i = v i := fun hh => h (funext hh)
    simp [eraseAvg, Matrix.diagonal, h, hn]

noncomputable def proj (n : ℕ) : Op n := by
  classical
  exact Matrix.diagonal (fun u => if u = (fun _ => false) then 1 else 0)

lemma proj_psd (n : ℕ) : (proj n).PosSemidef := by
  classical
  rw [proj, Matrix.posSemidef_diagonal_iff]
  intro u
  split <;> positivity

lemma proj_pow (n k : ℕ) (hk : k ≠ 0) : proj n ^ k = proj n := by
  classical
  unfold proj
  rw [Matrix.diagonal_pow]
  congr 1
  funext u
  simp only [Pi.pow_apply]
  split <;> simp [*]

lemma trace_proj (n : ℕ) : Matrix.trace (proj n) = 1 := by
  classical
  simp [proj, Matrix.trace_diagonal]

lemma moment_proj (n k : ℕ) (hk : k ≠ 0) : moment k (proj n) = 1 / (2:ℝ)^n := by
  rw [moment, proj_pow n k hk, trace_proj]
  norm_num

lemma moment_erase_all_proj_one : moment 8 (eraseAvg Finset.univ (proj 1)) = (1/2 : ℝ)^8 := by
  classical
  rw [erase_all, trace_proj, moment, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, pow_one, mul_one, Finset.sum_const, Finset.card_univ, bits_card,
    nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

lemma fin_one_univ : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext x
  fin_cases x
  simp

lemma all_masks_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
  classical
  ext S
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h : (0 : Fin 1) ∈ S
  · right
    ext x
    fin_cases x
    simp [h]
  · left
    ext x
    fin_cases x
    simp [h]

lemma lhs_exact : lhs8 (6/7) (proj 1) = (67/896 : ℝ) := by
  classical
  unfold lhs8
  rw [all_masks_one, Finset.sum_insert]
  · rw [Finset.sum_singleton, erase_none, moment_proj 1 8 (by decide), moment_erase_all_proj_one]
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin, Nat.sub_zero, Nat.sub_self,
      pow_zero, pow_one, mul_one, one_mul]
    norm_num
  · simp

lemma rhs_exact : rhs8 (proj 1) = (56/896 : ℝ) := by
  simp only [rhs8, moment_proj 1 2 (by decide)]
  norm_num

/-- The actual PSD qubit projection refutes Eq. (10) at permitted parameters. -/
theorem explicit_counterexample : (proj 1).PosSemidef ∧
    (0:ℝ) ≤ 6/7 ∧ 6/7 ≤ (1:ℝ) ∧ 1-6/7 ≤ (1:ℝ)/7 ∧
    rhs8 (proj 1) < lhs8 (6/7) (proj 1) := by
  refine ⟨proj_psd 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [lhs_exact,rhs_exact]
  norm_num

/-- Hence the universal original Case 1 is false, even on the PSD subclass at
one of its allowed exponent pairs p=2,q=8. -/
theorem published_case1_false : ¬ ∀ (n : ℕ) (ε : ℝ) (X : Op n),
    0 ≤ ε → ε ≤ 1 → 1-ε ≤ (1:ℝ)/7 → X.PosSemidef → lhs8 ε X ≤ rhs8 X := by
  intro h
  exact (not_le_of_gt explicit_counterexample.2.2.2.2)
    (h 1 (6/7) (proj 1) explicit_counterexample.2.1 explicit_counterexample.2.2.1
      explicit_counterexample.2.2.2.1 explicit_counterexample.1)

/-- For arbitrary matrices, the 2r-th power of the exact normalized Schatten
(2r)-norm is Tr((Xᴴ X)^r)/2^n. This eliminates any appeal to positivity of
arbitrary conditional traces in the statement of the original universal claim. -/
noncomputable def schattenEvenMoment {n : ℕ} (r : ℕ) (X : Op n) : ℝ :=
  moment r (Xᴴ * X)

noncomputable def sourceLHS8 {n : ℕ} (ε : ℝ) (X : Op n) : ℝ :=
  ∑ S : Finset (Fin n), (1-ε)^(n-S.card) * ε^S.card *
    schattenEvenMoment 4 (eraseAvg S X)

noncomputable def sourceRHS8 {n : ℕ} (X : Op n) : ℝ := (schattenEvenMoment 1 X)^4

lemma schattenEvenMoment_hermitian {n : ℕ} (r : ℕ) (X : Op n)
    (hX : X.IsHermitian) : schattenEvenMoment r X = moment (2*r) X := by
  unfold schattenEvenMoment moment
  rw [hX.eq, ←pow_two, ←pow_mul]

lemma eraseAvg_proj_one_psd (S : Finset (Fin 1)) : (eraseAvg S (proj 1)).PosSemidef := by
  classical
  have hm : S = ∅ ∨ S = Finset.univ := by
    have h : S ∈ (Finset.univ : Finset (Finset (Fin 1))) := Finset.mem_univ S
    rw [all_masks_one] at h
    simpa using h
  rcases hm with h|h
  · rw [h,erase_none]
    exact proj_psd 1
  · rw [h,erase_all,trace_proj,Matrix.posSemidef_diagonal_iff]
    intro u
    norm_num [Complex.le_def]

lemma sourceLHS8_eq : sourceLHS8 (6/7) (proj 1) = lhs8 (6/7) (proj 1) := by
  unfold sourceLHS8 lhs8
  apply Finset.sum_congr rfl
  intro S _
  rw [schattenEvenMoment_hermitian 4 _ (eraseAvg_proj_one_psd S).isHermitian]

lemma sourceRHS8_eq : sourceRHS8 (proj 1) = rhs8 (proj 1) := by
  unfold sourceRHS8 rhs8
  rw [schattenEvenMoment_hermitian 1 _ (proj_psd 1).isHermitian]

/-- The universal claim of Theorem 3.2 Case 1, restricted to its valid parameter
pair p=2,q=8 and raised to the eighth power. This is the exact normalized
Schatten expression on all complex n-qubit matrices, with no positivity
assumption in the universal statement. A counterexample refutes the original
all-parameter theorem. -/
theorem exact_source_case1_false : ¬ ∀ (n : ℕ) (ε : ℝ) (X : Op n),
    0 ≤ ε → ε ≤ 1 → 1-ε ≤ (1:ℝ)/7 → sourceLHS8 ε X ≤ sourceRHS8 X := by
  intro h
  have hh := h 1 (6/7) (proj 1) explicit_counterexample.2.1
    explicit_counterexample.2.2.1 explicit_counterexample.2.2.2.1
  rw [sourceLHS8_eq,sourceRHS8_eq] at hh
  exact not_le_of_gt explicit_counterexample.2.2.2.2 hh

/-- Exact arithmetic and physical matrix for the source counterexample. -/
theorem exact_source_witness : (proj 1).PosSemidef ∧
    sourceLHS8 (6/7) (proj 1) = 67/896 ∧ sourceRHS8 (proj 1) = 56/896 := by
  exact ⟨proj_psd 1, sourceLHS8_eq.trans lhs_exact, sourceRHS8_eq.trans rhs_exact⟩

#print axioms explicit_counterexample
#print axioms published_case1_false
#print axioms exact_source_case1_false
#print axioms exact_source_witness

end ErasureHC
