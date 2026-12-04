module
public import DuffusSandsCharges
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact scalar estimates for the optimal Duffus–Sands constant

All comparisons below are exact. The natural-power lower tangent is
Bernoulli's inequality; the integer-power comparison is finite geometric
summation, including negative exponents. No numerical approximation to
the algebraic threshold is used.
-/

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe w
variable {ι : Type w}
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

lemma inv_ge_two_sub (q : ℝ) (hq : 1 ≤ q) : 2 - q ≤ q⁻¹ := by
  have hq0 : 0 < q := by linarith
  have h : (2-q)*q ≤ 1 := by nlinarith [sq_nonneg (q-1)]
  simpa only [one_div] using (le_div_iff₀ hq0).mpr h

/-- Bernoulli's lower bound extends to every integer exponent. -/
lemma zpow_bernoulli (q : ℝ) (hq : 1 ≤ q) (z : ℤ) :
    1 + (z : ℝ)*(q-1) ≤ q^z := by
  cases z with
  | ofNat n =>
      change 1 + ((n:ℤ):ℝ)*(q-1) ≤ q^(n:ℤ)
      rw [Int.cast_natCast, zpow_natCast]
      exact one_add_mul_sub_le_pow (show (-1:ℝ) ≤ q by linarith) n
  | negSucc n =>
      have hq0 : 0 < q := by linarith
      have hb := one_add_mul_sub_le_pow
        (show (-1:ℝ) ≤ q⁻¹ by linarith [inv_nonneg.mpr hq0.le]) (n+1)
      rw [inv_pow] at hb
      rw [zpow_negSucc, Int.cast_negSucc]
      have hm := mul_le_mul_of_nonneg_left
        (show 1-q ≤ q⁻¹-1 by linarith [inv_ge_two_sub q hq])
        (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
      nlinarith [hb, hm]

/-- A supporting affine function of the integer exponent. -/
lemma pow_nat_tangent (q : ℝ) (hq : 1 ≤ q) (d n : ℕ) :
    q^d + ((n:ℝ)-(d:ℝ))*(q-1)*q^d ≤ q^n := by
  have hq0 : 0 < q := by linarith
  have h := zpow_bernoulli q hq ((n:ℤ)-(d:ℤ))
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast] at h
  have hh := (le_div_iff₀ (pow_pos hq0 d)).mp h
  convert hh using 1; ring

lemma pow_sum_tangent (s : Finset ι) (δ : ι → ℕ) (d : ℕ)
    (q : ℝ) (hq : 1 ≤ q) :
    (s.card:ℝ)*q^d +
      ((∑ a∈s, (δ a:ℝ))-(s.card:ℝ)*(d:ℝ))*(q-1)*q^d
      ≤ ∑ a∈s, q^(δ a) := by
  calc
    _ = ∑ a∈s, (q^d+((δ a:ℝ)-(d:ℝ))*(q-1)*q^d) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib]
      simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun a _ => pow_nat_tangent q hq d (δ a))

lemma pow_sum_mean (s : Finset ι) (δ : ι → ℕ) (d : ℕ)
    (q : ℝ) (hq : 1 ≤ q) (h : s.card*d ≤ ∑ a∈s, δ a) :
    (s.card:ℝ)*q^d ≤ ∑ a∈s, q^(δ a) := by
  have hR : (s.card:ℝ)*(d:ℝ) ≤ ∑ a∈s, (δ a:ℝ) := by exact_mod_cast h
  have hq0 : 0 ≤ q := by linarith
  apply le_trans _ (pow_sum_tangent s δ d q hq)
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hq))
      (pow_nonneg hq0 _))

lemma pow_sum_three_seven (s : Finset ι) (δ : ι → ℕ) (q : ℝ)
    (hq : 1 ≤ q) (hcard : s.card=3) (h : 7 ≤ ∑ a∈s, δ a) :
    2*q^2+q^3 ≤ ∑ a∈s, q^(δ a) := by
  have hR : (7:ℝ) ≤ ∑ a∈s, (δ a:ℝ) := by exact_mod_cast h
  have hdiff : 1 ≤ (∑ a∈s, (δ a:ℝ))-6 := by linarith
  have ht := pow_sum_tangent s δ 2 q hq
  rw [hcard] at ht
  norm_num at ht
  have hmul := mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hq)
  have hmul' := mul_le_mul_of_nonneg_right hmul (sq_nonneg q)
  calc
    _ = (3:ℝ)*q^2+1*(q-1)*q^2 := by ring
    _ ≤ (3:ℝ)*q^2+((∑ a∈s,(δ a:ℝ))-6)*(q-1)*q^2 :=
      add_le_add_right hmul' _
    _ ≤ _ := ht

/-- A finite inverse geometric sum, with no constant term. -/
def invGeom (q : ℝ) (n : ℕ) : ℝ :=
  ∑ j∈Finset.range n, (q⁻¹)^(j+1)

lemma invGeom_mul (q : ℝ) (hq : q ≠ 0) (n : ℕ) :
    (q-1)*invGeom q n = 1-(q⁻¹)^n := by
  have hh : (q-1)*q⁻¹=1-q⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hq, one_mul]
  unfold invGeom
  simp only [pow_succ, ← Finset.sum_mul]
  calc
    _ = (∑ j∈Finset.range n, (q⁻¹)^j)*((q-1)*q⁻¹) := by ring
    _ = _ := by rw [hh, geom_sum_mul_neg]

/-- The secant slope of the integer power between 1 and q. -/
def powSlope (q : ℝ) : ℤ → ℝ
  | .ofNat n => ∑ j∈Finset.range n, q^j
  | .negSucc n => -invGeom q (n+1)

lemma zpow_minus_one (q : ℝ) (hq : 0 < q) (z : ℤ) :
    q^z-1 = (q-1)*powSlope q z := by
  cases z with
  | ofNat n =>
      change q^(n:ℤ)-1 = (q-1)*(∑ j∈Finset.range n, q^j)
      rw [zpow_natCast]
      exact (mul_geom_sum q n).symm
  | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, powSlope, mul_neg, invGeom_mul q hq.ne']
      ring

lemma powSlope_mono (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (z : ℤ) :
    powSlope p z ≤ powSlope q z := by
  have hq : 0 < q := hp.trans_le hpq
  cases z with
  | ofNat n =>
      unfold powSlope
      exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hp.le hpq _)
  | negSucc n =>
      unfold powSlope
      apply neg_le_neg
      unfold invGeom
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ hq hp).mpr hpq) _

lemma zpow_sum_minus_card (s : Finset ι) (z : ι → ℤ) (q : ℝ)
    (hq : 0 < q) :
    (∑ a∈s,q^(z a))-(s.card:ℝ) =
      (q-1)*(∑ a∈s,powSlope q (z a)) := by
  calc
    _ = ∑ a∈s,(q^(z a)-1) := by rw [Finset.sum_sub_distrib]; simp
    _ = ∑ a∈s,(q-1)*powSlope q (z a) :=
      Finset.sum_congr rfl (fun a _ => zpow_minus_one q hq (z a))
    _ = _ := by rw [Finset.mul_sum]

/-- Once an integer-exponent power sum reaches its value at q=1,
it stays above that value for all larger q. -/
lemma zpow_sum_transport (s : Finset ι) (z : ι → ℤ) (p q : ℝ)
    (hp : 1 < p) (hpq : p ≤ q)
    (h : (s.card:ℝ) ≤ ∑ a∈s,p^(z a)) :
    (s.card:ℝ) ≤ ∑ a∈s,q^(z a) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have he := (sub_nonneg.mpr h)
  rw [zpow_sum_minus_card s z p hp0] at he
  have hs : 0 ≤ ∑ a∈s,powSlope p (z a) := by
    by_contra hn
    exact (not_lt_of_ge he) (mul_neg_of_pos_of_neg (sub_pos.mpr hp) (lt_of_not_ge hn))
  have hm : (∑ a∈s,powSlope p (z a)) ≤ ∑ a∈s,powSlope q (z a) :=
    Finset.sum_le_sum (fun a _ => powSlope_mono p q hp0 hpq (z a))
  apply sub_nonneg.mp
  rw [zpow_sum_minus_card s z q hq0]
  exact mul_nonneg (sub_nonneg.mpr (hp.le.trans hpq)) (hs.trans hm)

/-- The source's Boolean-cube-plus-top equality family is exactly
the seven-term inverse-geometric threshold. -/
lemma star_gap (q : ℝ) (hq : 0 < q) :
    (q-1)*(3-invGeom q 7) = 3*q+q^(-7:ℤ)-4 := by
  have he := zpow_minus_one q hq (-7)
  change q^(-7:ℤ)-1=(q-1)*(-invGeom q 7) at he
  nlinarith [he]

lemma star_condition_iff_series (q : ℝ) (hq : 1 < q) :
    4 ≤ 3*q+q^(-7:ℤ) ↔ invGeom q 7 ≤ 3 := by
  have hq0 : 0 < q := by linarith
  rw [← sub_nonneg, ← star_gap q hq0]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (sub_pos.mpr hq)
      (sub_neg.mpr (lt_of_not_ge hn)))
  · intro h
    exact mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr h)

lemma invGeom_strict (p q : ℝ) (hp : 0 < p) (hpq : p < q) (n : ℕ)
    (hn : 0 < n) : invGeom q n < invGeom p n := by
  have hq : 0 < q := hp.trans hpq
  unfold invGeom
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨0, Finset.mem_range.mpr hn⟩
  · intro j _
    exact pow_lt_pow_left₀ ((inv_lt_inv₀ hq hp).mpr hpq)
      (by positivity) (Nat.succ_ne_zero j)

lemma star_base_ge_127 (q : ℝ) (hq : 1 < q)
    (h : 4 ≤ 3*q+q^(-7:ℤ)) : (127:ℝ)/100 ≤ q := by
  have hs := (star_condition_iff_series q hq).mp h
  have hr : 3 < invGeom ((127:ℝ)/100) 7 := by
    norm_num [invGeom, Finset.sum_range_succ]
  by_contra hn
  have hm := invGeom_strict q ((127:ℝ)/100) (by linarith)
    (lt_of_not_ge hn) 7 (by decide)
  linarith

lemma star_poly_identity (q : ℝ) (hq : 0 < q) :
    q^7*((q-1)*(3-invGeom q 7)) = 3*q^8-4*q^7+1 := by
  have hz : q^(-7:ℤ)=(q^(7:ℕ))⁻¹ := by rfl
  have hc : q^(7:ℕ)*(q^(7:ℕ))⁻¹=1 := mul_inv_cancel₀ (pow_pos hq _).ne'
  rw [star_gap q hq, hz]
  calc
    _ = 3*q^8-4*q^7+q^7*(q^7)⁻¹ := by ring
    _ = _ := by rw [hc]

lemma star_poly_zero_iff (q : ℝ) (hq : 1 < q) :
    3*q^8-4*q^7+1=0 ↔ invGeom q 7=3 := by
  have hq0 : 0 < q := by linarith
  rw [← star_poly_identity q hq0]
  constructor
  · intro h
    have hh := (mul_eq_zero.mp h).resolve_left (pow_pos hq0 _).ne'
    have hh' := (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hq).ne'
    linarith
  · intro h
    rw [h, sub_self, mul_zero, mul_zero]

/-- The algebraic threshold has exactly one root greater than one. -/
theorem star_base_exists_unique :
    ∃! q : ℝ, 1 < q ∧ 3*q^8-4*q^7+1=0 := by
  let f : ℝ → ℝ := fun q => 3*q^8-4*q^7+1
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.mul (continuous_id.pow 8)).sub
      (continuous_const.mul (continuous_id.pow 7))).add continuous_const
  have hab : (127:ℝ)/100 ≤ 2 := by norm_num
  have hzero : (0:ℝ) ∈ Set.Icc (f ((127:ℝ)/100)) (f 2) := by
    constructor
    · norm_num [f]
    · norm_num [f]
  obtain ⟨q, hq, hqr⟩ := intermediate_value_Icc hab hf.continuousOn hzero
  have hq1 : 1 < q := by linarith [hq.1]
  have hqroot : 3*q^8-4*q^7+1=0 := hqr
  refine ⟨q, ⟨hq1,hqroot⟩, ?_⟩
  intro p hp
  have hsq := (star_poly_zero_iff q hq1).mp hqroot
  have hsp := (star_poly_zero_iff p hp.1).mp hp.2
  rcases lt_trichotomy p q with hpq | he | hqp
  · have h := invGeom_strict p q (by linarith [hp.1]) hpq 7 (by decide)
    linarith
  · exact he
  · have h := invGeom_strict q p (by linarith) hqp 7 (by decide)
    linarith

lemma star_threshold_from_root (q0 q : ℝ) (hq0 : 1 < q0) (hq : 1 < q)
    (hroot : 3*q0^8-4*q0^7+1=0) :
    4 ≤ 3*q+q^(-7:ℤ) ↔ q0 ≤ q := by
  have he := (star_poly_zero_iff q0 hq0).mp hroot
  rw [star_condition_iff_series q hq]
  constructor
  · intro h
    by_contra hn
    have hm := invGeom_strict q q0 (by linarith) (lt_of_not_ge hn) 7 (by decide)
    linarith
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hm := invGeom_strict q0 q (by linarith) hlt 7 (by decide)
      linarith
    · rw [← heq, he]

/-- One minimum: removing it shifts every remaining exponent by -1. -/
lemma r1_gate (q : ℝ) (hq : 1 ≤ q) (d : ℕ) :
    (d:ℝ)+1 ≤ q^d+(d:ℝ)/q := by
  have hb := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ q by linarith) d
  have hm := mul_le_mul_of_nonneg_left (inv_ge_two_sub q hq)
    (show 0 ≤ (d:ℝ) by positivity)
  rw [div_eq_mul_inv]
  nlinarith [hb, hm]

/-- A simple inductive growth test for the larger cases. -/
lemma affine_pow_gate (q C b : ℝ) (d0 : ℕ) (hq : 1 ≤ q)
    (hbase : b+(d0:ℝ) ≤ C*q^d0)
    (hstep : 1 ≤ (q-1)*(b+(d0:ℝ))) :
    ∀ d : ℕ, d0 ≤ d → b+(d:ℝ) ≤ C*q^d := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
      have hq' : 0 ≤ q := by linarith
      have h := mul_le_mul_of_nonneg_right ih hq'
      have hk : 0 ≤ (k:ℝ) := by positivity
      have hdiff := mul_nonneg (sub_nonneg.mpr hq) hk
      have he : 1 ≤ (q-1)*(b+((d0+k:ℕ):ℝ)) := by
        push_cast
        nlinarith [hstep, hdiff]
      rw [show d0+(k+1)=d0+k+1 by omega, pow_succ]
      push_cast at h he ⊢
      nlinarith

lemma r2_large_gate (q : ℝ) (hq : (127:ℝ)/100 ≤ q) (d : ℕ) (hd : 6≤d) :
    (d:ℝ)+2 ≤ 2*q^d := by
  have h := affine_pow_gate ((127:ℝ)/100) 2 2 6
    (by norm_num) (by norm_num) (by norm_num) d hd
  calc
    _ = 2+(d:ℝ) := by ring
    _ ≤ 2*((127:ℝ)/100)^d := h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hq _) (by norm_num)

lemma r3_large_gate (q : ℝ) (hq : (127:ℝ)/100 ≤ q) (d : ℕ) (hd : 3≤d) :
    (d:ℝ)+3 ≤ 3*q^d := by
  have h := affine_pow_gate ((127:ℝ)/100) 3 3 3
    (by norm_num) (by norm_num) (by norm_num) d hd
  calc
    _ = 3+(d:ℝ) := by ring
    _ ≤ 3*((127:ℝ)/100)^d := h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hq _) (by norm_num)

lemma r2_nonchain_gate (q : ℝ) (hq : (127:ℝ)/100 ≤ q) (d : ℕ) (hd : 2≤d) :
    (d:ℝ)+2 ≤ 2*q^(d+1) := by
  have h := affine_pow_gate ((127:ℝ)/100) 2 1 3
    (by norm_num) (by norm_num) (by norm_num) (d+1) (by omega)
  calc
    _ = 1+((d+1:ℕ):ℝ) := by push_cast; ring
    _ ≤ 2*((127:ℝ)/100)^(d+1) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hq _) (by norm_num)

/-- For the two-minimum chain case, the contribution of the minima
increases with the length of the initial single-predecessor segment. -/
lemma r2_chain_min_bound (q : ℝ) (hq : 1≤q) (d l : ℕ)
    (hl : 1≤l) (hld : l≤d) :
    q^(d+1)+q^(d-1) ≤ q^(d+l)+q^(d-l) := by
  have he1 : q^(d+l)=q^(d+1)*q^(l-1) := by
    rw [show d+l=d+1+(l-1) by omega, pow_add]
  have he2 : q^(d-1)=q^(d-l)*q^(l-1) := by
    rw [show d-1=d-l+(l-1) by omega, pow_add]
  have hp : q^(d-l)≤q^(d+1) := pow_le_pow_right₀ hq (by omega)
  have hk : 1≤q^(l-1) := one_le_pow₀ hq
  rw [he1, he2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hk)]

lemma r2_chain_single_gate (d : ℕ) (hd : 1≤d) (hd5 : d≤5) :
    (d:ℝ)+2 ≤
      (5/4:ℝ)^((d:ℤ)+1)+(5/4:ℝ)^((d:ℤ)-1)+(5/4:ℝ)^((d:ℤ)-3) := by
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma r2_chain_both_gate (d : ℕ) (hd : 1≤d) (hd5 : d≤5) :
    (d:ℝ)+2 ≤
      2*(5/4:ℝ)^d+(5/4:ℝ)^((d:ℤ)-4)+
        (if 2≤d then (5/4:ℝ)^((d:ℤ)-6) else 0) := by
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma r3_chain2_gate :
    (5:ℝ) ≤ 3*(5/4:ℝ)^2+(5/4:ℝ)^(-6:ℤ)+(5/4:ℝ)^(-8:ℤ) := by
  norm_num

#print axioms pow_sum_mean
#print axioms pow_sum_three_seven
#print axioms zpow_sum_transport
#print axioms star_base_exists_unique
#print axioms star_threshold_from_root
#print axioms r2_chain_single_gate
#print axioms r2_chain_both_gate
#print axioms r3_chain2_gate
end DuffusSands
end
