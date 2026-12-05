module
public import EH1962P5Schedule
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- A finite integer coefficient row, with a prescribed uniform RHS bound. -/
def codeRowBound (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) : ℕ :=
  max 1 ((∑ j ∈ (coeff i).support, (coeff i j).natAbs) + bound i)

def codeWeight (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 / (16 * (codeRowBound coeff bound 0 : ℝ))
  | i+1 => codeWeight coeff bound i / (4 * (codeRowBound coeff bound (i+1) : ℝ))

def codeDelta (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (j : ℕ) : ℝ :=
  (1/2) * ∑' i, codeWeight coeff bound i * (coeff i j : ℝ)

def codeConstant (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) : ℝ :=
  (1/2) * ∑' i, codeWeight coeff bound i *
    (∑ j ∈ (coeff i).support, (coeff i j : ℝ))

def codeTarget {P : Type*} (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (rhs : ℕ → P → ℤ) (p : P) : ℝ :=
  (∑' i, codeWeight coeff bound i * (rhs i p : ℝ)) - codeConstant coeff bound

private def codeRowAbs (coeff : ℕ → (ℕ →₀ ℤ)) (i : ℕ) : ℝ :=
  ∑ j ∈ (coeff i).support, |(coeff i j : ℝ)|

private theorem codeRowBound_ge_one (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) :
    1 ≤ (codeRowBound coeff bound i : ℝ) := by
  exact_mod_cast (le_max_left 1 ((∑ j ∈ (coeff i).support, (coeff i j).natAbs) + bound i))

private theorem codeRowBound_pos (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) :
    0 < (codeRowBound coeff bound i : ℝ) :=
  lt_of_lt_of_le zero_lt_one (codeRowBound_ge_one coeff bound i)

private theorem codeRowAbs_bound (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) :
    codeRowAbs coeff i + (bound i : ℝ) ≤ (codeRowBound coeff bound i : ℝ) := by
  have hh := le_max_right 1 ((∑ j ∈ (coeff i).support, (coeff i j).natAbs) + bound i)
  have hcast :
      ((∑ j ∈ (coeff i).support, (coeff i j).natAbs) + bound i : ℕ) ≤
        codeRowBound coeff bound i := hh
  have hr := (Nat.cast_le (α := ℝ)).mpr hcast
  simpa [codeRowAbs, Nat.cast_sum, Int.cast_abs] using hr

private theorem codeRowAbs_nonneg (coeff : ℕ → (ℕ →₀ ℤ)) (i : ℕ) :
    0 ≤ codeRowAbs coeff i := by
  unfold codeRowAbs
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem codeWeight_pos (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) :
    0 < codeWeight coeff bound i := by
  induction i with
  | zero =>
      rw [codeWeight]
      exact div_pos zero_lt_one (mul_pos (by norm_num) (codeRowBound_pos coeff bound 0))
  | succ i ih =>
      rw [codeWeight]
      exact div_pos ih (mul_pos (by norm_num) (codeRowBound_pos coeff bound (i+1)))

private theorem codeWeight_times_bound_zero (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    codeWeight coeff bound 0 * (codeRowBound coeff bound 0 : ℝ) = 1/16 := by
  rw [codeWeight]
  have hn := ne_of_gt (codeRowBound_pos coeff bound 0)
  field_simp

private theorem codeWeight_times_bound_succ (coeff : ℕ → (ℕ →₀ ℤ))
    (bound : ℕ → ℕ) (i : ℕ) :
    codeWeight coeff bound (i+1) * (codeRowBound coeff bound (i+1) : ℝ) =
      codeWeight coeff bound i / 4 := by
  rw [codeWeight]
  have hn := ne_of_gt (codeRowBound_pos coeff bound (i+1))
  field_simp

private theorem codeWeight_le_times_bound (coeff : ℕ → (ℕ →₀ ℤ))
    (bound : ℕ → ℕ) (i : ℕ) :
    codeWeight coeff bound i ≤
      codeWeight coeff bound i * (codeRowBound coeff bound i : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (codeRowBound_ge_one coeff bound i)
    (codeWeight_pos coeff bound i).le
  simpa using h

private theorem codeWeight_times_bound_le (coeff : ℕ → (ℕ →₀ ℤ))
    (bound : ℕ → ℕ) (i : ℕ) :
    codeWeight coeff bound i * (codeRowBound coeff bound i : ℝ) ≤
      (1/16 : ℝ) * (1/4 : ℝ)^i := by
  induction i with
  | zero => rw [codeWeight_times_bound_zero]; simp
  | succ i ih =>
      rw [codeWeight_times_bound_succ]
      calc
        codeWeight coeff bound i / 4 ≤
            ((1/16 : ℝ) * (1/4 : ℝ)^i) / 4 :=
          div_le_div_of_nonneg_right
            ((codeWeight_le_times_bound coeff bound i).trans ih) (by norm_num)
        _ = (1/16 : ℝ) * (1/4 : ℝ)^(i+1) := by rw [pow_succ]; ring

private theorem codeWeight_tail_bound (coeff : ℕ → (ℕ →₀ ℤ))
    (bound : ℕ → ℕ) (i j : ℕ) :
    codeWeight coeff bound (j+(i+1)) * (codeRowBound coeff bound (j+(i+1)) : ℝ) ≤
      (codeWeight coeff bound i / 4) * (1/4 : ℝ)^j := by
  induction j with
  | zero => simp [codeWeight_times_bound_succ]
  | succ j ih =>
      rw [show j+1+(i+1) = (j+(i+1))+1 by omega, codeWeight_times_bound_succ]
      calc
        codeWeight coeff bound (j+(i+1)) / 4 ≤
            ((codeWeight coeff bound i / 4) * (1/4 : ℝ)^j) / 4 :=
          div_le_div_of_nonneg_right
            ((codeWeight_le_times_bound coeff bound (j+(i+1))).trans ih) (by norm_num)
        _ = (codeWeight coeff bound i / 4) * (1/4 : ℝ)^(j+1) := by
          rw [pow_succ]; ring

private theorem geo_four_summable : Summable (fun i : ℕ => (1/4 : ℝ)^i) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem geo_four_sum : (∑' i : ℕ, (1/4 : ℝ)^i) = (4/3 : ℝ) := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem code_bound_summable (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    Summable (fun i => codeWeight coeff bound i * (codeRowBound coeff bound i : ℝ)) := by
  apply (geo_four_summable.mul_left (1/16 : ℝ)).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (codeWeight_pos coeff bound i).le
      (codeRowBound_pos coeff bound i).le)]
  exact codeWeight_times_bound_le coeff bound i

private theorem code_bound_sum (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    (∑' i, codeWeight coeff bound i * (codeRowBound coeff bound i : ℝ)) ≤ 1/12 := by
  calc
    _ ≤ ∑' i : ℕ, (1/16 : ℝ) * (1/4 : ℝ)^i :=
      (code_bound_summable coeff bound).tsum_le_tsum
        (codeWeight_times_bound_le coeff bound) (geo_four_summable.mul_left (1/16 : ℝ))
    _ = 1/12 := by rw [tsum_mul_left, geo_four_sum]; norm_num

private def codeEntry (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i j : ℕ) : ℝ :=
  codeWeight coeff bound i * (coeff i j : ℝ)

private theorem codeEntry_zero {coeff : ℕ → (ℕ →₀ ℤ)} (bound : ℕ → ℕ) {i j : ℕ}
    (h : j ∉ (coeff i).support) : codeEntry coeff bound i j = 0 := by
  simp [codeEntry, Finsupp.notMem_support_iff.mp h]

private theorem codeEntry_abs_row (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (i : ℕ) :
    (∑' j, |codeEntry coeff bound i j|) =
      codeWeight coeff bound i * codeRowAbs coeff i := by
  rw [tsum_eq_sum (s := (coeff i).support) (fun j hj => by simp [codeEntry_zero bound hj])]
  unfold codeRowAbs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [codeEntry, abs_mul, abs_of_nonneg (codeWeight_pos coeff bound i).le]

private theorem codeEntry_abs_summable (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    Summable (fun p : ℕ × ℕ => |codeEntry coeff bound p.1 p.2|) := by
  apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |codeEntry coeff bound p.1 p.2|)
    (fun p => abs_nonneg _)).2
  constructor
  · intro i
    exact summable_of_ne_finset_zero (s := (coeff i).support)
      (fun j hj => by simp [codeEntry_zero bound hj])
  · apply (code_bound_summable coeff bound).of_norm_bounded
    intro i
    rw [codeEntry_abs_row, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (codeWeight_pos coeff bound i).le (codeRowAbs_nonneg coeff i))]
    apply mul_le_mul_of_nonneg_left _ (codeWeight_pos coeff bound i).le
    have h := codeRowAbs_bound coeff bound i
    linarith [Nat.cast_nonneg (α := ℝ) (bound i)]

private theorem codeEntry_abs_total_bound (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    (∑' p : ℕ × ℕ, |codeEntry coeff bound p.1 p.2|) ≤ 1/12 := by
  rw [(codeEntry_abs_summable coeff bound).tsum_prod]
  refine le_trans ((codeEntry_abs_summable coeff bound).prod.tsum_le_tsum
    (fun i => ?_) (code_bound_summable coeff bound)) (code_bound_sum coeff bound)
  rw [codeEntry_abs_row]
  apply mul_le_mul_of_nonneg_left _ (codeWeight_pos coeff bound i).le
  linarith [codeRowAbs_bound coeff bound i, Nat.cast_nonneg (α := ℝ) (bound i)]

private theorem codeDelta_le_col (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (j : ℕ) :
    |codeDelta coeff bound j| ≤ (1/2) * ∑' i, |codeEntry coeff bound i j| := by
  unfold codeDelta
  change |(1/2 : ℝ) * ∑' i, codeEntry coeff bound i j| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := (codeEntry_abs_summable coeff bound).prod_symm.prod_factor j
  change Summable (fun i => |codeEntry coeff bound i j|) at h
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => codeEntry coeff bound i j)
    (by simpa only [Real.norm_eq_abs] using h)

/-- The coefficient-column perturbations are absolutely summable. -/
theorem codeDelta_summable_abs (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    Summable (fun j => |codeDelta coeff bound j|) := by
  apply ((codeEntry_abs_summable coeff bound).prod_symm.prod.mul_left (1/2 : ℝ)).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_abs]
  exact codeDelta_le_col coeff bound j

theorem codeDelta_abs_bound (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    (∑' j, |codeDelta coeff bound j|) ≤ 1/24 := by
  calc
    _ ≤ ∑' j, (1/2 : ℝ) * ∑' i, |codeEntry coeff bound i j| :=
      (codeDelta_summable_abs coeff bound).tsum_le_tsum
        (codeDelta_le_col coeff bound)
        ((codeEntry_abs_summable coeff bound).prod_symm.prod.mul_left (1/2 : ℝ))
    _ = (1/2 : ℝ) * ∑' p : ℕ × ℕ, |codeEntry coeff bound p.1 p.2| := by
      rw [tsum_mul_left, (codeEntry_abs_summable coeff bound).tsum_comm,
        ← (codeEntry_abs_summable coeff bound).tsum_prod]
    _ ≤ 1/24 := by
      linarith [codeEntry_abs_total_bound coeff bound]

theorem codeSigned_delta_abs_bound (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (η : ℕ → Bool) :
    |∑' j, bitSign (η j) * codeDelta coeff bound j| ≤ 1/24 := by
  have ha : Summable (fun j => ‖bitSign (η j) * codeDelta coeff bound j‖) := by
    simpa [Real.norm_eq_abs, abs_mul, bitSign_abs] using codeDelta_summable_abs coeff bound
  calc
    _ ≤ ∑' j, ‖bitSign (η j) * codeDelta coeff bound j‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ha
    _ = ∑' j, |codeDelta coeff bound j| := by
      simp [Real.norm_eq_abs, abs_mul, bitSign_abs]
    _ ≤ 1/24 := codeDelta_abs_bound coeff bound

theorem codeDelta_zero_of_coeff_zero (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (j : ℕ) (h : ∀ i, coeff i j = 0) : codeDelta coeff bound j = 0 := by
  simp [codeDelta, h]

theorem codeDelta_support (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (h : ∀ i j, coeff i j ≠ 0 → PairLabel j) :
    ∀ j, ¬ PairLabel j → codeDelta coeff bound j = 0 := by
  intro j hj
  apply codeDelta_zero_of_coeff_zero
  intro i
  by_contra hh
  exact hj (h i j hh)

private def codeRowRaw (coeff : ℕ → (ℕ →₀ ℤ)) (i : ℕ) : ℝ :=
  ∑ j ∈ (coeff i).support, (coeff i j : ℝ)

private def codeRowSigned (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) : ℝ :=
  ∑ j ∈ (coeff i).support, bitSign (η j) * (coeff i j : ℝ)

private def codeRowBits (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) : ℤ :=
  (coeff i).sum (fun j c => c * (if η j then 1 else 0))

private theorem codeRowRaw_abs (coeff : ℕ → (ℕ →₀ ℤ)) (i : ℕ) :
    |codeRowRaw coeff i| ≤ codeRowAbs coeff i := by
  exact Finset.abs_sum_le_sum_abs _ _

private theorem codeRowSigned_abs (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) :
    |codeRowSigned coeff η i| ≤ codeRowAbs coeff i := by
  unfold codeRowSigned codeRowAbs
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [abs_mul, bitSign_abs, one_mul]

private theorem codeRowBits_cast (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) :
    (codeRowBits coeff η i : ℝ) =
      ∑ j ∈ (coeff i).support, (coeff i j : ℝ) * (if η j then 1 else 0) := by
  simp only [codeRowBits, Finsupp.sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j hj
  cases η j <;> simp

private theorem codeRowBits_abs (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) :
    |(codeRowBits coeff η i : ℝ)| ≤ codeRowAbs coeff i := by
  rw [codeRowBits_cast]
  unfold codeRowAbs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  cases η j <;> simp

private theorem codeRowBits_identity (coeff : ℕ → (ℕ →₀ ℤ)) (η : ℕ → Bool) (i : ℕ) :
    (codeRowSigned coeff η i + codeRowRaw coeff i)/2 = (codeRowBits coeff η i : ℝ) := by
  rw [codeRowBits_cast]
  unfold codeRowSigned codeRowRaw
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  cases η j <;> norm_num [bitSign]; ring

private theorem code_weighted_summable {coeff : ℕ → (ℕ →₀ ℤ)} {bound : ℕ → ℕ}
    {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ (codeRowBound coeff bound i : ℝ)) :
    Summable (fun i => codeWeight coeff bound i * f i) := by
  apply (code_bound_summable coeff bound).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (codeWeight_pos coeff bound i).le]
  exact mul_le_mul_of_nonneg_left (h i) (codeWeight_pos coeff bound i).le

private theorem code_weighted_abs_summable {coeff : ℕ → (ℕ →₀ ℤ)} {bound : ℕ → ℕ}
    {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ (codeRowBound coeff bound i : ℝ)) :
    Summable (fun i => |codeWeight coeff bound i * f i|) := by
  apply (code_bound_summable coeff bound).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (codeWeight_pos coeff bound i).le]
  exact mul_le_mul_of_nonneg_left (h i) (codeWeight_pos coeff bound i).le

private theorem code_raw_summable (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) :
    Summable (fun i => codeWeight coeff bound i * codeRowRaw coeff i) := by
  apply code_weighted_summable
  intro i
  have h := codeRowRaw_abs coeff i
  linarith [codeRowAbs_bound coeff bound i, Nat.cast_nonneg (α := ℝ) (bound i)]

private theorem code_signed_summable (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (η : ℕ → Bool) :
    Summable (fun i => codeWeight coeff bound i * codeRowSigned coeff η i) := by
  apply code_weighted_summable
  intro i
  have h := codeRowSigned_abs coeff η i
  linarith [codeRowAbs_bound coeff bound i, Nat.cast_nonneg (α := ℝ) (bound i)]

private theorem code_rhs_abs {P : Type*} {rhs : ℕ → P → ℤ} {bound : ℕ → ℕ}
    (hbound : ∀ i p, (rhs i p).natAbs ≤ bound i) (i : ℕ) (p : P) :
    |(rhs i p : ℝ)| ≤ (bound i : ℝ) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (hbound i p)
  simpa [Int.cast_abs] using h

private theorem code_rhs_summable {P : Type*} (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (rhs : ℕ → P → ℤ) (hbound : ∀ i p, (rhs i p).natAbs ≤ bound i) (p : P) :
    Summable (fun i => codeWeight coeff bound i * (rhs i p : ℝ)) := by
  apply code_weighted_summable
  intro i
  linarith [code_rhs_abs hbound i p, codeRowAbs_bound coeff bound i, codeRowAbs_nonneg coeff i]

theorem codeTarget_abs_bound {P : Type*} (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (rhs : ℕ → P → ℤ) (hbound : ∀ i p, (rhs i p).natAbs ≤ bound i) (p : P) :
    |codeTarget coeff bound rhs p| ≤ 1/12 := by
  let f : ℕ → ℝ := fun i => (rhs i p : ℝ) - codeRowRaw coeff i / 2
  have hf : ∀ i, |f i| ≤ (codeRowBound coeff bound i : ℝ) := by
    intro i
    have htri := abs_sub (rhs i p : ℝ) (codeRowRaw coeff i / 2)
    have hraw := codeRowRaw_abs coeff i
    have hrhs := code_rhs_abs hbound i p
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at htri
    dsimp [f]
    linarith [codeRowAbs_bound coeff bound i, codeRowAbs_nonneg coeff i]
  have heq : codeTarget coeff bound rhs p = ∑' i, codeWeight coeff bound i * f i := by
    unfold codeTarget codeConstant
    change (∑' i, codeWeight coeff bound i * (rhs i p : ℝ)) -
      (1/2) * (∑' i, codeWeight coeff bound i * codeRowRaw coeff i) =
      ∑' i, codeWeight coeff bound i * f i
    rw [← tsum_mul_left]
    rw [← Summable.tsum_sub (code_rhs_summable coeff bound rhs hbound p)
      ((code_raw_summable coeff bound).mul_left (1/2 : ℝ))]
    congr 1
    funext i
    dsimp [f]
    ring
  rw [heq]
  have ha := code_weighted_abs_summable hf
  calc
    _ ≤ ∑' i, |codeWeight coeff bound i * f i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun i => codeWeight coeff bound i * f i)
        (by simpa only [Real.norm_eq_abs] using ha)
    _ ≤ ∑' i, codeWeight coeff bound i * (codeRowBound coeff bound i : ℝ) :=
      ha.tsum_le_tsum (fun i => by
        rw [abs_mul, abs_of_nonneg (codeWeight_pos coeff bound i).le]
        exact mul_le_mul_of_nonneg_left (hf i) (codeWeight_pos coeff bound i).le)
        (code_bound_summable coeff bound)
    _ ≤ 1/12 := code_bound_sum coeff bound

theorem codeTarget_continuous {P : Type*} [TopologicalSpace P]
    (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (rhs : ℕ → P → ℤ)
    (hbound : ∀ i p, (rhs i p).natAbs ≤ bound i)
    (hcont : ∀ i, Continuous (rhs i)) :
    Continuous (codeTarget coeff bound rhs) := by
  unfold codeTarget
  apply Continuous.sub _ continuous_const
  refine continuous_tsum ?_ (code_bound_summable coeff bound) ?_
  · intro i
    have hc : Continuous (fun z : ℤ => (z : ℝ)) := continuous_of_discreteTopology
    exact continuous_const.mul (hc.comp (hcont i))
  · intro i p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (codeWeight_pos coeff bound i).le]
    apply mul_le_mul_of_nonneg_left _ (codeWeight_pos coeff bound i).le
    linarith [code_rhs_abs hbound i p, codeRowAbs_bound coeff bound i, codeRowAbs_nonneg coeff i]

private theorem codeSigned_delta_eq (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (η : ℕ → Bool) :
    (∑' j, bitSign (η j) * codeDelta coeff bound j) =
      (1/2) * ∑' i, codeWeight coeff bound i * codeRowSigned coeff η i := by
  let f : ℕ → ℕ → ℝ := fun i j => codeEntry coeff bound i j * bitSign (η j)
  have hs : Summable (Function.uncurry f) := by
    apply (codeEntry_abs_summable coeff bound).of_norm_bounded
    intro p
    simp [f, Function.uncurry, Real.norm_eq_abs, abs_mul, bitSign_abs]
  calc
    _ = ∑' j, (1/2 : ℝ) * ∑' i, f i j := by
      congr 1
      funext j
      unfold codeDelta
      change bitSign (η j) * ((1/2 : ℝ) * ∑' i, codeEntry coeff bound i j) =
        (1/2 : ℝ) * ∑' i, codeEntry coeff bound i j * bitSign (η j)
      rw [tsum_mul_right]
      ring
    _ = (1/2 : ℝ) * ∑' i, ∑' j, f i j := by
      rw [tsum_mul_left, hs.tsum_comm]
    _ = _ := by
      congr 1
      congr 1
      funext i
      rw [tsum_eq_sum (s := (coeff i).support) (fun j hj => by simp [f, codeEntry_zero bound hj])]
      unfold codeRowSigned
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [f, codeEntry]
      ring

private theorem codeSigned_delta_equation (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ) (η : ℕ → Bool) :
    (∑' j, bitSign (η j) * codeDelta coeff bound j) + codeConstant coeff bound =
      ∑' i, codeWeight coeff bound i * (codeRowBits coeff η i : ℝ) := by
  rw [codeSigned_delta_eq]
  unfold codeConstant
  change (1/2 : ℝ) * (∑' i, codeWeight coeff bound i * codeRowSigned coeff η i) +
    (1/2 : ℝ) * (∑' i, codeWeight coeff bound i * codeRowRaw coeff i) = _
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((code_signed_summable coeff bound η).mul_left (1/2 : ℝ))
      ((code_raw_summable coeff bound).mul_left (1/2 : ℝ))]
  congr 1
  funext i
  rw [← codeRowBits_identity]
  ring

/-- Integer digits in this rapidly decreasing scale cannot cancel an
earlier nonzero digit. -/
private theorem code_integer_no_carry (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (z : ℕ → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ (codeRowBound coeff bound i : ℝ)) :
    (∑' i, codeWeight coeff bound i * (z i : ℝ)) = 0 ↔ ∀ i, z i = 0 := by
  constructor
  · intro hsum
    by_contra h
    push Not at h
    let k := Nat.find h
    have hk : z k ≠ 0 := Nat.find_spec h
    have hl : ∀ i < k, z i = 0 := by
      intro i hi
      by_contra hn
      exact Nat.find_min h hi hn
    have hs := code_weighted_summable hz
    have hprefix :
        (∑ j ∈ Finset.range (k+1), codeWeight coeff bound j * (z j : ℝ)) =
          codeWeight coeff bound k * (z k : ℝ) := by
      rw [Finset.sum_range_succ]
      have hzero : (∑ j ∈ Finset.range k, codeWeight coeff bound j * (z j : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hl j (Finset.mem_range.mp hj)]
        simp
      rw [hzero, zero_add]
    let g : ℕ → ℝ := fun j => codeWeight coeff bound (j+(k+1)) * (z (j+(k+1)) : ℝ)
    have hg : ∀ j, |g j| ≤ (codeWeight coeff bound k/4) * (1/4 : ℝ)^j := by
      intro j
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (codeWeight_pos coeff bound (j+(k+1))).le]
      exact (mul_le_mul_of_nonneg_left (hz (j+(k+1)))
        (codeWeight_pos coeff bound (j+(k+1))).le).trans
          (codeWeight_tail_bound coeff bound k j)
    have hag : Summable (fun j => |g j|) := by
      apply (geo_four_summable.mul_left (codeWeight coeff bound k/4)).of_norm_bounded
      intro j
      rw [Real.norm_eq_abs, abs_abs]
      exact hg j
    have htail : |∑' j, g j| ≤ codeWeight coeff bound k/3 := by
      calc
        _ ≤ ∑' j, |g j| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := g)
            (by simpa only [Real.norm_eq_abs] using hag)
        _ ≤ ∑' j : ℕ, (codeWeight coeff bound k/4) * (1/4 : ℝ)^j :=
          hag.tsum_le_tsum hg (geo_four_summable.mul_left (codeWeight coeff bound k/4))
        _ = codeWeight coeff bound k/3 := by rw [tsum_mul_left, geo_four_sum]; ring
    have hsplit := hs.sum_add_tsum_nat_add (k+1)
    rw [hsum, hprefix] at hsplit
    change codeWeight coeff bound k * (z k : ℝ) + (∑' j, g j) = 0 at hsplit
    have hzint : (1 : ℤ) ≤ |z k| := Int.one_le_abs hk
    have hzreal : 1 ≤ |(z k : ℝ)| := by exact_mod_cast hzint
    have hbig : codeWeight coeff bound k ≤ |codeWeight coeff bound k * (z k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (codeWeight_pos coeff bound k).le]
      simpa using mul_le_mul_of_nonneg_left hzreal (codeWeight_pos coeff bound k).le
    have heq : codeWeight coeff bound k * (z k : ℝ) = -(∑' j, g j) := by linarith
    rw [heq, abs_neg] at hbig
    linarith [codeWeight_pos coeff bound k]
  · intro h
    simp [h]

/-- Exact scalar coding of every finite-row integer equation, with no
carries. The target depends continuously on each input coordinate. -/
theorem code_no_carry {P : Type*} (coeff : ℕ → (ℕ →₀ ℤ)) (bound : ℕ → ℕ)
    (rhs : ℕ → P → ℤ) (hbound : ∀ i p, (rhs i p).natAbs ≤ bound i)
    (p : P) (η : ℕ → Bool) :
    (∑' j, bitSign (η j) * codeDelta coeff bound j) = codeTarget coeff bound rhs p ↔
      ∀ i, (coeff i).sum (fun j c => c * (if η j then 1 else 0)) = rhs i p := by
  let z : ℕ → ℤ := fun i => codeRowBits coeff η i - rhs i p
  have hz : ∀ i, |(z i : ℝ)| ≤ (codeRowBound coeff bound i : ℝ) := by
    intro i
    dsimp [z]
    rw [Int.cast_sub]
    calc
      _ ≤ |(codeRowBits coeff η i : ℝ)| + |(rhs i p : ℝ)| := abs_sub _ _
      _ ≤ codeRowAbs coeff i + (bound i : ℝ) :=
        add_le_add (codeRowBits_abs coeff η i) (code_rhs_abs hbound i p)
      _ ≤ _ := codeRowAbs_bound coeff bound i
  have hb : Summable (fun i => codeWeight coeff bound i * (codeRowBits coeff η i : ℝ)) := by
    apply code_weighted_summable
    intro i
    linarith [codeRowBits_abs coeff η i, codeRowAbs_bound coeff bound i,
      Nat.cast_nonneg (α := ℝ) (bound i)]
  have hsum : (∑' i, codeWeight coeff bound i * (z i : ℝ)) =
      (∑' j, bitSign (η j) * codeDelta coeff bound j) - codeTarget coeff bound rhs p := by
    have heq := codeSigned_delta_equation coeff bound η
    unfold codeTarget
    -- Express the residual in rowwise form using absolutely convergent sums.
    have hsub :
        (∑' i, codeWeight coeff bound i * (z i : ℝ)) =
        (∑' i, codeWeight coeff bound i * (codeRowBits coeff η i : ℝ)) -
          (∑' i, codeWeight coeff bound i * (rhs i p : ℝ)) := by
      rw [← hb.tsum_sub (code_rhs_summable coeff bound rhs hbound p)]
      congr 1
      funext i
      dsimp [z]
      push_cast
      ring
    rw [hsub, ← heq]
    ring
  rw [← sub_eq_zero, ← hsum, code_integer_no_carry coeff bound z hz]
  simp [z, codeRowBits, sub_eq_zero]

end ErdosHanani1962
