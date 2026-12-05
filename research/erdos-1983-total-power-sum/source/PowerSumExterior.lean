module
public import PowerSumExteriorAccretive

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000

namespace Erdos1983PowerSum
open Finset Polynomial
open scoped BigOperators Classical

/-- Reversed finite coefficient vector. Its last coordinate is one. -/
def exteriorCoeff {n : ℕ} (z : Fin n → ℂ) (j : ℕ) : ℂ :=
  if j ≤ n then (recipPolynomial z).coeff (n-j) else 0

theorem exteriorCoeff_zero_after {n : ℕ} (z : Fin n → ℂ) :
    ∀ i ≥ n+1, exteriorCoeff z i = 0 := by
  intro i hi
  simp [exteriorCoeff, show ¬ i ≤ n by omega]

theorem exteriorCoeff_last {n : ℕ} (z : Fin n → ℂ) :
    exteriorCoeff z n = 1 := by
  simp [exteriorCoeff, recipPolynomial_coeff_zero]

/-- The reversed coefficient vector annihilates each actual geometric row. -/
theorem exteriorCoeff_annihilates {n : ℕ} (z : Fin n → ℂ) (l : Fin n)
    (hl : z l ≠ 0) :
    (∑ j ∈ range (n+1), (z l)^j * exteriorCoeff z j) = 0 := by
  have he := recipPolynomial_eval_coeffs z (z l)⁻¹
  rw [recipPolynomial_eval_of_ne_zero z l hl] at he
  calc
    _ = ∑ j ∈ range (n+1), (z l)^(n-j) * exteriorCoeff z (n-j) := by
      simpa using (Finset.sum_range_reflect
        (fun j => (z l)^j * exteriorCoeff z j) (n+1)).symm
    _ = ∑ j ∈ range (n+1), (z l)^n * ((recipPolynomial z).coeff j * ((z l)⁻¹)^j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by
        have := Finset.mem_range.mp hj
        omega
      have hsub : n-(n-j) = j := by omega
      rw [exteriorCoeff,if_pos (Nat.sub_le n j), hsub, pow_sub₀ _ hl hjn, inv_pow]
      ring
    _ = 0 := by rw [← Finset.mul_sum, ← he, mul_zero]

/-- A single geometric row splits into the accretive inverse convolution
and the remaining strictly positive-power convolution. -/
theorem exteriorCoeff_row {n : ℕ} (z : Fin n → ℂ) (l : Fin n)
    (hl : z l ≠ 0) (i : ℕ) (hi : i ≤ n) :
    forwardAcc ((z l)⁻¹) (exteriorCoeff z) (i+1) +
      ∑ k ∈ range n, (z l)^(k+1) * exteriorCoeff z (i+(k+1)) = 0 := by
  let v := z l
  let x := exteriorCoeff z
  have hv : v ≠ 0 := hl
  change forwardAcc v⁻¹ x (i+1) + (∑ k ∈ range n,v^(k+1)*x (i+(k+1))) = 0
  have hann : (∑ j ∈ range (n+1), (v⁻¹)^i * (v^j * x j)) = 0 := by
    rw [← Finset.mul_sum, exteriorCoeff_annihilates z l hl, mul_zero]
  have hsplit : n+1 = (i+1)+(n-i) := by omega
  have hsum :
      (∑ j ∈ range (n+1), (v⁻¹)^i * (v^j * x j)) =
      (∑ j ∈ range (i+1), (v⁻¹)^i * (v^j * x j)) +
      (∑ k ∈ range (n-i), (v⁻¹)^i * (v^((i+1)+k)*x ((i+1)+k))) := by
    conv_lhs => rw [hsplit,Finset.sum_range_add]
  have hfirst : (∑ j ∈ range (i+1),(v⁻¹)^i*(v^j*x j)) =
      forwardAcc v⁻¹ x (i+1) := by
    rw [forwardAcc_eq_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp hj
      omega
    rw [inv_pow_sub₀ hv hjle, inv_pow]
    ring
  have hsecond : (∑ k ∈ range (n-i),(v⁻¹)^i*(v^(i+1+k)*x (i+1+k))) =
      ∑ k ∈ range (n-i), v^(k+1)*x (i+(k+1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hi' : i+1+k = i+(k+1) := by omega
    rw [hi', pow_add,inv_pow]
    have hne : v^i ≠ 0 := pow_ne_zero _ hv
    calc
      _ = ((v^i)⁻¹ * v^i) * (v^(k+1)*x (i+(k+1))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne,one_mul]
  have hext : (∑ k ∈ range (n-i),v^(k+1)*x (i+(k+1))) =
      ∑ k ∈ range n,v^(k+1)*x (i+(k+1)) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.sub_le n i))
    intro k hk hnk
    have hge : n-i ≤ k := by
      simpa only [Finset.mem_range, not_lt] using hnk
    have hz : x (i+(k+1))=0 := exteriorCoeff_zero_after z _ (by omega)
    rw [hz,mul_zero]
  rw [hsum,hfirst,hsecond,hext] at hann
  exact hann

def exteriorBack {n : ℕ} (z : Fin n → ℂ) (i : ℕ) : ℂ :=
  ∑ l : Fin n, forwardAcc ((z l)⁻¹) (exteriorCoeff z) (i+1)

def exteriorFront {n : ℕ} (z : Fin n → ℂ) (i : ℕ) : ℂ :=
  ∑ k ∈ range n, powerSum z (k+1) * exteriorCoeff z (i+(k+1))

theorem exterior_row_zero {n : ℕ} (z : Fin n → ℂ) (hz : ∀ l, z l ≠ 0)
    (i : ℕ) (hi : i ≤ n) :
    exteriorBack z i + exteriorFront z i = 0 := by
  unfold exteriorBack exteriorFront
  have hconv : (∑ k ∈ range n, powerSum z (k+1)*exteriorCoeff z (i+(k+1))) =
      ∑ l : Fin n, ∑ k ∈ range n, (z l)^(k+1)*exteriorCoeff z (i+(k+1)) := by
    simp only [powerSum,Finset.sum_mul]
    exact Finset.sum_comm
  rw [hconv, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun l _ => exteriorCoeff_row z l (hz l) i hi)

theorem exterior_back_form {n : ℕ} (z : Fin n → ℂ) (hz : ∀ l, 1 ≤ ‖z l‖) :
    (n:ℝ) / 2 * (∑ i ∈ range (n+1), ‖exteriorCoeff z i‖^2) ≤
      ∑ i ∈ range (n+1), (exteriorBack z i * star (exteriorCoeff z i)).re := by
  let x := exteriorCoeff z
  have hzinv : ∀ l : Fin n, ‖(z l)⁻¹‖ ≤ 1 := by
    intro l
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hz l)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => (∑ i ∈ range (n+1),‖x i‖^2)/2)
    (g := fun l => ∑ i ∈ range (n+1), (forwardAcc ((z l)⁻¹) x (i+1) * star (x i)).re)
    (fun l _ => forwardAcc_half ((z l)⁻¹) x (hzinv l) (n+1))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Finset.sum_comm] at h
  have he : (∑ i ∈ range (n+1), (exteriorBack z i * star (x i)).re) =
      ∑ i ∈ range (n+1), ∑ l : Fin n,
        (forwardAcc ((z l)⁻¹) x (i+1) * star (x i)).re := by
    simp [exteriorBack, x, Finset.sum_mul, Complex.re_sum]
  change (n:ℝ)/2 * (∑ i ∈ range (n+1), ‖x i‖^2) ≤
    ∑ i ∈ range (n+1), (exteriorBack z i * star (x i)).re
  rw [he]
  linarith

theorem exterior_front_form {n : ℕ} (z : Fin n → ℂ) :
    (∑ i ∈ range (n+1), ((-exteriorFront z i) * star (exteriorCoeff z i)).re) ≤
      powerTotal z * ∑ i ∈ range (n+1), ‖exteriorCoeff z i‖^2 := by
  let x := exteriorCoeff z
  have h := Finset.sum_le_sum (s := range n)
    (f := fun k => ∑ i ∈ range (n+1), ((-powerSum z (k+1) * x (i+(k+1))) * star (x i)).re)
    (g := fun k => ‖(-powerSum z (k+1))‖ * ∑ i ∈ range (n+1), ‖x i‖^2)
    (fun k _ => exterior_shift_form (-powerSum z (k+1)) x (n+1) (k+1)
      (exteriorCoeff_zero_after z))
  rw [Finset.sum_comm] at h
  simp only [norm_neg, ← Finset.sum_mul] at h
  have he : (∑ i ∈ range (n+1), ((-exteriorFront z i) * star (x i)).re) =
      ∑ i ∈ range (n+1), ∑ k ∈ range n, ((-powerSum z (k+1) * x (i+(k+1))) * star (x i)).re := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold exteriorFront
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [x, neg_mul]
  change (∑ i ∈ range (n+1), ((-exteriorFront z i) * star (x i)).re) ≤
    powerTotal z * ∑ i ∈ range (n+1), ‖x i‖^2
  rw [he]
  exact h

/-- The full linear lower order, for arbitrary complex tuples outside the
open unit disk. Multiplicities arbitrary; this in particular applies to
the original strict exterior domain in Erdős (1983), p.489. -/
theorem exterior_total_lower {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, 1 ≤ ‖z i‖) :
    (n : ℝ)/2 ≤ powerTotal z := by
  have hne : ∀ i : Fin n, z i ≠ 0 := by
    intro i hi
    have hbad := hz i
    rw [hi,norm_zero] at hbad
    norm_num at hbad
  let E : ℝ := ∑ i ∈ range (n+1), ‖exteriorCoeff z i‖^2
  have hE : 0 < E := by
    have hh : ‖exteriorCoeff z n‖^2 ≤ E := by
      apply Finset.single_le_sum (f := fun i => ‖exteriorCoeff z i‖^2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    rw [exteriorCoeff_last] at hh
    simp at hh
    linarith
  have hb := exterior_back_form z hz
  have hf := exterior_front_form z
  have he : (∑ i ∈ range (n+1), (exteriorBack z i * star (exteriorCoeff z i)).re) =
      ∑ i ∈ range (n+1), ((-exteriorFront z i) * star (exteriorCoeff z i)).re := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh := exterior_row_zero z hne i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [show exteriorBack z i = -exteriorFront z i by linear_combination hh]
  rw [he] at hb
  have hfinal : (n:ℝ)/2 * E ≤ powerTotal z * E := hb.trans hf
  exact le_of_mul_le_mul_right hfinal hE

#print axioms exterior_total_lower
end Erdos1983PowerSum
