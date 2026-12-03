import ErasureCounterexample
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp

/-! Literal real-exponent normalized Schatten formulation of Eq. (10).
Singular values are the square roots of the eigenvalues of Xᴴ X. We express
its p-th norm power as the normalized sum of the (p/2)-th powers of those
nonnegative eigenvalues, then prove its even-integer evaluation agrees with
the trace-power formulation certified in ErasureCounterexample.lean. -/

open scoped BigOperators ComplexOrder
open Matrix
namespace ErasureHC

noncomputable def schattenPower {n : ℕ} (p : ℝ) (X : Op n) : ℝ :=
  (∑ i : Bits n, ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i) ^ (p/2)) /
    (2:ℝ)^n

noncomputable def schattenNorm {n : ℕ} (p : ℝ) (X : Op n) : ℝ :=
  (schattenPower p X)^(1/p)

lemma schattenPower_nonneg {n : ℕ} (p : ℝ) (X : Op n) : 0 ≤ schattenPower p X := by
  unfold schattenPower
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i) _)

lemma schattenNorm_nonneg {n : ℕ} (p : ℝ) (X : Op n) : 0 ≤ schattenNorm p X :=
  Real.rpow_nonneg (schattenPower_nonneg p X) _

lemma schattenNorm_pow {n : ℕ} {p : ℝ} (hp : p ≠ 0) (X : Op n) :
    (schattenNorm p X)^p = schattenPower p X := by
  unfold schattenNorm
  rw [← Real.rpow_mul (schattenPower_nonneg p X)]
  have h : 1/p*p=1 := by field_simp
  rw [h,Real.rpow_one]

lemma trace_pow_eigenvalues {n : ℕ} (M : Op n) (hM : M.IsHermitian) (r : ℕ) :
    (Matrix.trace (M^r)).re = ∑ i : Bits n, (hM.eigenvalues i)^r := by
  classical
  let U := hM.eigenvectorUnitary
  let D : Op n := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))
  let f := Unitary.conjStarAlgAut ℂ (Op n) U
  have hdiag : M = f D := hM.spectral_theorem
  have hp : M^r = f (D^r) := by rw [map_pow, ←hdiag]
  rw [hp]
  change (Matrix.trace (f (D^r))).re = _
  have htrace : Matrix.trace (f (D^r)) = Matrix.trace (D^r) := by
    dsimp [f]
    rw [Matrix.trace_mul_cycle]
    simp
  rw [htrace]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum, ←Complex.ofReal_pow]

lemma schattenPower_even {n : ℕ} (r : ℕ) (X : Op n) :
    schattenPower (2*(r:ℝ)) X = schattenEvenMoment r X := by
  unfold schattenPower schattenEvenMoment moment
  rw [trace_pow_eigenvalues (Xᴴ*X) (Matrix.isHermitian_conjTranspose_mul_self X)]
  have h : 2*(r:ℝ)/2 = (r:ℝ) := by ring
  simp only [h,Real.rpow_natCast]

lemma schattenPower_eight {n : ℕ} (X : Op n) : schattenPower 8 X = schattenEvenMoment 4 X := by
  convert schattenPower_even 4 X using 1
  norm_num

lemma schattenPower_two {n : ℕ} (X : Op n) : schattenPower 2 X = schattenEvenMoment 1 X := by
  convert schattenPower_even 1 X using 1
  norm_num

/-- The actual left side of Eq. (10), before taking the q-th root. -/
noncomputable def erasurePower {n : ℕ} (ε q : ℝ) (X : Op n) : ℝ :=
  ∑ S : Finset (Fin n), (1-ε)^(n-S.card) * ε^S.card * (schattenNorm q (eraseAvg S X))^q

noncomputable def erasureNorm {n : ℕ} (ε q : ℝ) (X : Op n) : ℝ :=
  (erasurePower ε q X)^(1/q)

lemma erasurePower_nonneg {n : ℕ} {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (q : ℝ) (X : Op n) : 0 ≤ erasurePower ε q X := by
  unfold erasurePower
  apply Finset.sum_nonneg
  intro S _
  exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr he1) _) (pow_nonneg he0 _))
    (Real.rpow_nonneg (schattenNorm_nonneg q _) _)

lemma erasureNorm_pow {n : ℕ} {ε q : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hq : q ≠ 0)
    (X : Op n) : (erasureNorm ε q X)^q = erasurePower ε q X := by
  unfold erasureNorm
  rw [←Real.rpow_mul (erasurePower_nonneg he0 he1 q X)]
  have h : 1/q*q=1 := by field_simp
  rw [h,Real.rpow_one]

lemma erasurePower_eight {n : ℕ} (ε : ℝ) (X : Op n) : erasurePower ε 8 X = sourceLHS8 ε X := by
  unfold erasurePower sourceLHS8
  apply Finset.sum_congr rfl
  intro S _
  rw [schattenNorm_pow (by norm_num : (8:ℝ) ≠ 0),schattenPower_eight]

lemma schattenNorm_two_eight {n : ℕ} (X : Op n) : (schattenNorm 2 X)^(8:ℝ) = sourceRHS8 X := by
  unfold schattenNorm sourceRHS8
  rw [←Real.rpow_mul (schattenPower_nonneg 2 X)]
  have h : (1/(2:ℝ))*8 = (4:ℕ) := by norm_num
  rw [h,Real.rpow_natCast,schattenPower_two]

/-- Literal full-parameter Case 1 of Bao–Dong–Ou–Yao Thm3.2 / Eq. (10)
is false. This formulation uses the actual normalized Schatten norms obtained
from the spectrum of Xᴴ X for every finite real exponent p,q, and the
normalized partial trace on the full n-qubit tensor-product basis. -/
theorem original_case1_full_false : ¬ ∀ (n : ℕ) (p q ε : ℝ) (X : Op n),
    1 ≤ p → p ≤ 2 → 2 ≤ q → 0 ≤ ε → ε ≤ 1 →
    1-ε ≤ (p-1)/(q-1) → erasureNorm ε q X ≤ schattenNorm p X := by
  intro H
  have h := H 1 2 8 (6/7) (proj 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hnon : 0 ≤ erasureNorm (6/7) 8 (proj 1) :=
    Real.rpow_nonneg (erasurePower_nonneg (by norm_num) (by norm_num) 8 (proj 1)) _
  have hh := Real.rpow_le_rpow hnon h (by norm_num : (0:ℝ) ≤ 8)
  rw [erasureNorm_pow (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num : (6/7:ℝ) ≤ 1)
      (by norm_num : (8:ℝ) ≠ 0), erasurePower_eight, schattenNorm_two_eight,
      exact_source_witness.2.1, exact_source_witness.2.2] at hh
  norm_num at hh

#print axioms original_case1_full_false
end ErasureHC
