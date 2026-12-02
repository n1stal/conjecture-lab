module

public import PisotDefs
public import TraceBounds

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 10000


namespace PisotM2Trace

private theorem add_losses {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1/a) + (b - 1/b) ≤ a*b - 1/(a*b) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ha hb))]

private theorem sum_losses {ι : Type*} (s : Finset ι) (R : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ R i) :
    ∑ i ∈ s, (R i - 1 / R i) ≤ s.prod R - 1 / s.prod R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ : ∀ i ∈ s, 1 ≤ R i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h₂ : 1 ≤ R a := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (add_le_add_right (ih h₁) _).trans (add_losses h₂ (Finset.one_le_prod₀ h₁))

private theorem two_losses {h c : ℝ} (hh : 2 ≤ h) (hh' : h ≤ 4) :
    -6 ≤ h * (2*c^2 - 1) - 8*c := by
  have hpos : 0 < h := by linarith
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith [sq_nonneg (h*c-2), mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) (sub_nonpos.mpr hh')]


private theorem norm_product {q : ℝ} (hq : IsIntegral ℤ q) :
    let f := (minpoly ℚ q).map (algebraMap ℚ ℂ)
    ‖f.roots.prod‖ = |((minpoly ℤ q).coeff 0 : ℝ)| := by
  let f := (minpoly ℤ q).map (algebraMap ℤ ℂ)
  have he : (minpoly ℚ q).map (algebraMap ℚ ℂ) = f := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hq, Polynomial.map_map]
    rfl
  change ‖((minpoly ℚ q).map (algebraMap ℚ ℂ)).roots.prod‖ = _
  rw [he]
  have h := (IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hq).map _)
  have hh := congrArg norm h
  simpa [f, Polynomial.coeff_map, norm_mul, norm_pow] using hh.symm


private theorem root_data {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q) :
    let f := minpoly ℚ q
    (f.aroots ℂ).Nodup ∧ (q : ℂ) ∈ f.aroots ℂ ∧
    (∀ z ∈ f.aroots ℂ, z ≠ (q : ℂ) → ‖z‖ < 1) ∧
    (minpoly ℤ q).coeff 0 ≠ 0 := by
  have hint : IsIntegral ℚ q := h.2.1.tower_top
  have hroot : Polynomial.aeval (q : ℂ) (minpoly ℚ q) = 0 := by
    change Polynomial.aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) q) _ = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  refine ⟨Polynomial.nodup_roots (PerfectField.separable_of_irreducible (minpoly.irreducible hint)).map,
    Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, hroot⟩,
    fun z hz => h.2.2 z (Polynomial.mem_aroots.mp hz).2, ?_⟩
  intro hzero
  have hn := minpoly.coeff_zero_ne_zero hint (show q ≠ 0 by linarith [h.1])
  apply hn
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.2.1, Polynomial.coeff_map, hzero, map_zero]

private theorem absNorm_eq_one {q u : ℝ} {a : ℤ} (ha : a ≠ 0) (hu : 0 < u)
    (hlt : q < 2*u) (hnorm : |(a : ℝ)| ≤ q/u) : |(a : ℝ)| = 1 := by
  have : |(a : ℝ)| < 2 := hnorm.trans_lt ((div_lt_iff₀ hu).mpr hlt)
  have hbound : |a| < 2 := by exact_mod_cast this
  have haPos : 0 < |a| := abs_pos.mpr ha
  have hunit : |a| = 1 := by omega
  exact_mod_cast hunit


open Polynomial
open scoped BigOperators

private noncomputable def factors (s : Finset ℂ) : ℂ[X] := ∏ z ∈ s, (X - C z)

private lemma inverse_sums (s : Finset ℂ) (h : ∀ z ∈ s, z ≠ 0) :
    let f := factors s
    (∑ z ∈ s, z⁻¹) * f.coeff 0 = -f.coeff 1 ∧
    (∑ z ∈ s, z⁻¹ ^ 2) * (f.coeff 0)^2 = (f.coeff 1)^2 - 2*f.coeff 0*f.coeff 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [factors, coeff_one, coeff_reverse, revAt, Function.Embedding.coeFn_mk, nextCoeff]
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    have ha₀ := h a (Finset.mem_insert_self _ _)
    have e : factors (insert a s) = X * factors s - C a * factors s := by
      simp [factors, ha, sub_mul]
    simp only [e, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      zero_sub, Finset.sum_insert ha]
    constructor
    · linear_combination -a * h₁ - (factors s).coeff 0 * inv_mul_cancel₀ ha₀
    · linear_combination a^2 * h₂ + (factors s).coeff 0 ^ 2 * (a⁻¹*a+1) * inv_mul_cancel₀ ha₀

private lemma reverse_linear (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [show revAt 1 0 = 1 by rfl]; simp [coeff_one]
  · rw [show revAt 1 1 = 0 by rfl]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_one, coeff_X, coeff_C]

private lemma direct_sums (s : Finset ℂ) :
    let f := (factors s).reverse
    (∑ z ∈ s, z) = -f.coeff 1 ∧
    (∑ z ∈ s, z ^ 2) = (f.coeff 1)^2 - 2*f.coeff 2 ∧ f.coeff 0 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [factors, coeff_one, coeff_reverse, revAt, Function.Embedding.coeFn_mk, nextCoeff]
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂,h₀⟩ := ih
    have e : (factors (insert a s)).reverse =
        (factors s).reverse - C a * (X * (factors s).reverse) := by
      unfold factors
      rw [Finset.prod_insert ha, reverse_mul_of_domain, reverse_linear, sub_mul, one_mul, mul_assoc]
    simp only [e, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, Finset.sum_insert ha]
    rw [h₁,h₂,h₀]
    exact ⟨by ring, by ring, by ring⟩


private theorem trace_integers {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (s : Finset ℂ) (hs : s.val = (minpoly ℚ q).aroots ℂ)
    (hnz : ∀ z ∈ s, z ≠ 0) (hu : |((minpoly ℤ q).coeff 0 : ℝ)| = 1) :
    ∃ a b c : ℤ,
      (∑ z ∈ s, z.re) = a ∧
      (∑ z ∈ s, (z-z⁻¹).re) = b ∧
      (∑ z ∈ s, (z^2-z⁻¹^2).re) = c ∧ Even (c-b) := by
  let p := minpoly ℤ q
  let f := factors s
  have hf : f = p.map (algebraMap ℤ ℂ) := by
    have H := (IsAlgClosed.splits ((minpoly ℚ q).map (algebraMap ℚ ℂ))).eq_prod_roots
    rw [show ((minpoly ℚ q).map (algebraMap ℚ ℂ)).leadingCoeff = 1 from
      (minpoly.monic h.2.1.tower_top).map _, C_1, one_mul] at H
    change _ = (((minpoly ℚ q).aroots ℂ).map _).prod at H
    rw [← hs] at H
    change (s.val.map (fun z => X - C z)).prod = _
    rw [← H, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.2.1, Polynomial.map_map]
    rfl
  have hc (i : ℕ) : f.coeff i = ((p.coeff i : ℤ) : ℂ) := by simp [hf]
  let R (i : ℕ) : ℤ := p.coeff (revAt f.natDegree i)
  have hr (i : ℕ) : f.reverse.coeff i = (R i : ℂ) := by rw [coeff_reverse, hc]
  obtain ⟨ds,dt,_⟩ := direct_sums s
  obtain ⟨vs,vt⟩ := inverse_sums s hnz
  change _ = -f.reverse.coeff 1 at ds
  change _ = f.reverse.coeff 1 ^ 2 - 2*f.reverse.coeff 2 at dt
  change _ * f.coeff 0 = -f.coeff 1 at vs
  change _ * f.coeff 0 ^ 2 = f.coeff 1 ^ 2 - 2*f.coeff 0*f.coeff 2 at vt
  rw [hr] at ds
  rw [hr,hr] at dt
  rw [hc,hc] at vs
  rw [hc,hc,hc] at vt
  have hc₀ : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    change |(p.coeff 0 : ℝ)| = 1 at hu
    rcases abs_choice (p.coeff 0 : ℝ) with H|H <;> rw [H] at hu
    · left; exact_mod_cast hu
    · right; exact_mod_cast (show (p.coeff 0 : ℝ) = -1 by linarith)
  have hsq : (p.coeff 0 : ℂ)^2 = 1 := by rcases hc₀ with H|H <;> simp [H]
  have v₁ : ∑ z ∈ s, z⁻¹ = -(p.coeff 1 : ℂ)*p.coeff 0 := by
    linear_combination (p.coeff 0 : ℂ)*vs - (∑ z ∈ s, z⁻¹)*hsq
  rw [hsq,mul_one] at vt
  let a := -(R 1)
  let b := a + p.coeff 1 * p.coeff 0
  let c := R 1 ^ 2 - 2*R 2 - (p.coeff 1 ^ 2 - 2*p.coeff 0*p.coeff 2)
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · simpa [a,Complex.re_sum] using congrArg Complex.re ds
  · simp only [Complex.sub_re, Finset.sum_sub_distrib, ← Complex.re_sum, ds, v₁]
    simp [b,a]
  · simp only [Complex.sub_re, Finset.sum_sub_distrib, ← Complex.re_sum, dt, vt]
    simp [c, pow_two,Complex.mul_re]
  · obtain ⟨i,hi⟩ := Int.even_mul_succ_self (R 1)
    rcases hc₀ with H|H
    · obtain ⟨j,hj⟩ := Int.even_mul_succ_self (p.coeff 1)
      refine ⟨i-j-R 2+p.coeff 2, ?_⟩
      dsimp [c,b,a]; rw [H]; linarith
    · obtain ⟨j,hj⟩ := Int.even_mul_pred_self (p.coeff 1)
      refine ⟨i-j-R 2-p.coeff 2, ?_⟩
      dsimp [c,b,a]; rw [H]; linarith

private lemma losses_at (w : ℂ) (hw : 0 < ‖w‖) (h₁ : ‖w‖ ≤ 1) :
    let a := 1/‖w‖
    |(w - w⁻¹).re| ≤ a - 1/a ∧
    |(w^2 - w⁻¹^2).re| ≤ a^2 - 1/a^2 ∧
    (a + 1/a ≤ 4 → (w^2-w⁻¹^2).re - 8*(w-w⁻¹).re ≤ 6*(a-1/a)) := by
  let a := 1/‖w‖
  let c := w.re / ‖w‖
  have hc : |c| ≤ 1 := by
    rw [show |c| = |w.re| / ‖w‖ by simp [c, abs_div, abs_of_pos hw]]
    exact (div_le_one hw).mpr (Complex.abs_re_le_norm w)
  have ha : 1 ≤ a := (one_le_div hw).mpr h₁
  have ha' : 0 < a := by linarith
  have hd : 0 ≤ a - 1/a := by have := (div_le_one ha').mpr ha; linarith
  have hh : 2 ≤ a+1/a := by
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have U : (w-w⁻¹).re = -(a-1/a)*c := by
    simp [Complex.inv_re, Complex.normSq_eq_norm_sq, a, c]
    field_simp <;> ring
  have V : (w^2-w⁻¹^2).re = -(a-1/a)*(a+1/a)*(2*c^2-1) := by
    rw [inv_pow, Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow]
    have hr : (w^2).re = 2*w.re^2 - ‖w‖^2 := by
      simp only [pow_two, Complex.mul_re]
      nlinarith [Complex.sq_norm_sub_sq_re w]
    rw [hr]
    simp only [a,c]; field_simp <;> ring
  change _ ≤ a-1/a ∧ _ ≤ a^2-1/a^2 ∧ _
  rw [U,V]
  have hc₂ : |2*c^2-1| ≤ 1 := by
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith [sq_nonneg c, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ c+1) (by linarith : c-1 ≤ 0)]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul, abs_neg, abs_of_nonneg hd]; nlinarith [mul_le_mul_of_nonneg_left hc hd]
  · have hh' : 0 ≤ a+1/a := by linarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hd, abs_of_nonneg hh']
    calc _ ≤ (a-1/a)*(a+1/a) := by nlinarith [mul_le_mul_of_nonneg_left hc₂ (mul_nonneg hd hh')]
         _ = _ := by ring_nf
  · intro h'
    change _ ≤ 6*(a-1/a)
    nlinarith [mul_le_mul_of_nonneg_left (two_losses (c := c) hh h') hd]

private theorem total_losses (r : Finset ℂ) (B : ℝ)
    (hr : ∀ w ∈ r, 0 < ‖w‖ ∧ ‖w‖ ≤ 1) (hp : ∏ w ∈ r, (1/‖w‖) = B) (hB : B < 2) :
    |∑ w ∈ r, (w-w⁻¹).re| ≤ B-1/B ∧
    |∑ w ∈ r, (w^2-w⁻¹^2).re| ≤ B^2-1/B^2 ∧
    (∑ w ∈ r, (w^2-w⁻¹^2).re) - 8*(∑ w ∈ r, (w-w⁻¹).re) ≤ 6*(B-1/B) := by
  classical
  let R (w : ℂ) := 1/‖w‖
  have H : ∀ w ∈ r, 1 ≤ R w := fun w hw => (one_le_div (hr w hw).1).mpr (hr w hw).2
  have S := sum_losses r R H
  change r.prod R = B at hp
  rw [hp] at S
  have H₂ : ∀ w ∈ r, 1 ≤ (R w)^2 := fun w hw => one_le_pow₀ (H w hw)
  have S₂ := sum_losses r (fun w => R w^2) H₂
  rw [Finset.prod_pow, hp] at S₂
  have leB (w) (hw : w ∈ r) : R w ≤ B := by
    rw [← hp, ← Finset.mul_prod_erase r R hw]
    exact le_mul_of_one_le_right (by linarith [H w hw])
      (Finset.one_le_prod₀ fun i hi => H i (Finset.mem_of_mem_erase hi))
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw =>
    (losses_at w (hr w hw).1 (hr w hw).2).1).trans S), ?_, ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw =>
      (losses_at w (hr w hw).1 (hr w hw).2).2.1).trans S₂)
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun w hw => (losses_at w (hr w hw).1 (hr w hw).2).2.2 ?_).trans ?_
    · have ha := H w hw
      have := (div_le_one (by linarith : 0 < R w)).mpr ha
      change R w + 1/R w ≤ 4
      linarith [leB w hw]
    · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left S (by norm_num)

private lemma param {a x b : ℝ} (h : a ≤ x) (h' : x < b) :
    ∃ t : ℝ, 0 ≤ t ∧ x = (a+b*t)/(1+t) := by
  refine ⟨(x-a)/(b-x), by positivity, ?_⟩
  have H : 0 < b-x := by linarith
  have H' : 0 < 1+(x-a)/(b-x) := by positivity
  apply (eq_div_iff H'.ne').mpr
  field_simp; ring

private lemma first_bounds {q u : ℝ} (hu : 1 < u) (h : u ≤ q) :
    let T := q-1/q+u-1/u
    let D := q/u-u/q
    2*u-2/u ≤ T-D ∧ T+D ≤ 2*q-2/q ∧
    (u < q → 0 < q-1/q-u+1/u-D) := by
  have Q : 0 < q := by linarith
  have U : 0 < u := by linarith
  dsimp
  constructor
  · field_simp
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ q-1)) (by linarith : 0 ≤ u-1)]
  constructor
  · field_simp
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ q-1)) (by linarith : 0 ≤ u-1)]
  · intro h'
    field_simp
    nlinarith [mul_pos (mul_pos (sub_pos.mpr h') (by linarith : 0 < q-1)) (by linarith : 0 < u-1)]

private lemma sq_lower {q u : ℝ} (hu : 1 < u) (h : u ≤ q) :
    0 ≤ q^2-1/q^2-u^2+1/u^2 - ((q/u)^2-(u/q)^2) := by
  have Q : 0 < q := by linarith
  have U : 0 < u := by linarith
  have H := (first_bounds (q := q^2) (u := u^2) (by nlinarith [sq_nonneg (u-1)])
    (by gcongr)).2.2
  rcases h.eq_or_lt with rfl|hs
  · simp
  · have := H (by gcongr)
    rw [div_pow,div_pow]; linarith

private lemma inverse_sums3 (s : Finset ℂ) (h : ∀ z ∈ s, z ≠ 0) :
    let f := factors s
    (∑ z ∈ s, z⁻¹ ^ 3) * (f.coeff 0)^3 =
      -(f.coeff 1)^3 + 3*f.coeff 0*f.coeff 1*f.coeff 2 - 3*(f.coeff 0)^2*f.coeff 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [factors, coeff_one, coeff_reverse, revAt, Function.Embedding.coeFn_mk, nextCoeff]
  | @insert a s ha ih =>
    have ha₀ := h a (Finset.mem_insert_self _ _)
    have e : factors (insert a s) = X * factors s - C a * factors s := by
      simp [factors, ha, sub_mul]
    simp only [e, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      zero_sub, Finset.sum_insert ha]
    have ih' := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    linear_combination -a^3 * ih' - (factors s).coeff 0 ^ 3 * ((a⁻¹*a)^2 + a⁻¹*a + 1) * inv_mul_cancel₀ ha₀

private lemma direct_sums3 (s : Finset ℂ) :
    let f := (factors s).reverse
    (∑ z ∈ s, z ^ 3) = -(f.coeff 1)^3 + 3*f.coeff 1*f.coeff 2 - 3*f.coeff 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [factors, coeff_one, coeff_reverse, revAt, Function.Embedding.coeFn_mk, nextCoeff]
  | @insert a s ha ih =>
    obtain ⟨_,_,h₀⟩ := direct_sums s
    have e : (factors (insert a s)).reverse =
        (factors s).reverse - C a * (X * (factors s).reverse) := by
      unfold factors
      rw [Finset.prod_insert ha, reverse_mul_of_domain, reverse_linear, sub_mul, one_mul, mul_assoc]
    simp only [e, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, Finset.sum_insert ha]
    rw [ih,h₀]
    ring

private theorem total_losses3 (r : Finset ℂ) (B : ℝ)
    (hr : ∀ w ∈ r, 0 < ‖w‖ ∧ ‖w‖ ≤ 1) (hp : ∏ w ∈ r, (1/‖w‖) = B) (_hB : B < 2) :
    |∑ w ∈ r, (w^3-w⁻¹^3).re| ≤ B^3-1/B^3 := by
  let R (w : ℂ) := 1/‖w‖
  have H : ∀ w ∈ r, 1 ≤ R w := fun w hw => (one_le_div (hr w hw).1).mpr (hr w hw).2
  have H₃ : ∀ w ∈ r, 1 ≤ (R w)^3 := fun w hw => one_le_pow₀ (H w hw)
  have S := sum_losses r (fun w => R w^3) H₃
  change r.prod R = B at hp
  rw [Finset.prod_pow, hp] at S
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw => ?_).trans S)
  have hi : 0 < ‖w^3‖ := by rw [norm_pow]; exact pow_pos (hr w hw).1 _
  have hj : ‖w^3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (hr w hw).1.le (hr w hw).2
  have hh := (losses_at (w^3) hi hj).1
  rw [← inv_pow, norm_pow] at hh
  simp only [R, div_pow, one_pow]
  exact hh


private theorem trace_rat_coeffs {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (s : Finset ℂ) (hs : s.val = (minpoly ℚ q).aroots ℂ)
    (hnz : ∀ z ∈ s, z ≠ 0) (hu : |((minpoly ℤ q).coeff 0 : ℝ)| = 1) :
    let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
    let A := C (P.coeff 0) * P
    let B := P.reverse
    ∃ a b c : ℤ,
      A.coeff 0 = B.coeff 0 ∧ B.coeff 0 = 1 ∧
      A.coeff 1 = B.coeff 1 + (a:ℂ) ∧
      A.coeff 2 = B.coeff 2 + (a:ℂ)*B.coeff 1 + (b:ℂ) ∧
      A.coeff 3 = B.coeff 3 + (a:ℂ)*B.coeff 2 + (b:ℂ)*B.coeff 1 + (c:ℂ) ∧
      (∑ z ∈ s, (z-z⁻¹).re) = (a:ℝ) ∧
      (∑ z ∈ s, (z^2-z⁻¹^2).re) = (2*(b:ℝ)-(a:ℝ)^2) ∧
      (∑ z ∈ s, (z^3-z⁻¹^3).re) = (3*(c:ℝ)-3*(a:ℝ)*b+(a:ℝ)^3) := by
  let p := minpoly ℤ q
  let f := factors s
  have hf : f = p.map (algebraMap ℤ ℂ) := by
    have H := (IsAlgClosed.splits ((minpoly ℚ q).map (algebraMap ℚ ℂ))).eq_prod_roots
    rw [show ((minpoly ℚ q).map (algebraMap ℚ ℂ)).leadingCoeff = 1 from
      (minpoly.monic h.2.1.tower_top).map _, C_1, one_mul] at H
    change _ = (((minpoly ℚ q).aroots ℂ).map _).prod at H
    rw [← hs] at H
    change (s.val.map (fun z => X - C z)).prod = _
    rw [← H, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.2.1, Polynomial.map_map]
    rfl
  have hc (i : ℕ) : f.coeff i = ((p.coeff i : ℤ) : ℂ) := by simp [hf]
  let R (i : ℕ) : ℤ := p.coeff (revAt f.natDegree i)
  have hr (i : ℕ) : f.reverse.coeff i = (R i : ℂ) := by rw [coeff_reverse, hc]
  obtain ⟨ds,dt,hB0⟩ := direct_sums s
  obtain ⟨vs,vt⟩ := inverse_sums s hnz
  have ds3 := direct_sums3 s
  have vs3 := inverse_sums3 s hnz
  change _ = -f.reverse.coeff 1 at ds
  change _ = f.reverse.coeff 1 ^ 2 - 2*f.reverse.coeff 2 at dt
  change _ = -(f.reverse.coeff 1)^3 + 3*f.reverse.coeff 1*f.reverse.coeff 2 - 3*f.reverse.coeff 3 at ds3
  change _ * f.coeff 0 = -f.coeff 1 at vs
  change _ * f.coeff 0 ^ 2 = f.coeff 1 ^ 2 - 2*f.coeff 0*f.coeff 2 at vt
  change _ * f.coeff 0 ^ 3 = -(f.coeff 1)^3 + 3*f.coeff 0*f.coeff 1*f.coeff 2 - 3*(f.coeff 0)^2*f.coeff 3 at vs3
  let A (i : ℕ) : ℤ := p.coeff 0 * p.coeff i
  let a := A 1 - R 1
  let b := A 2 - R 2 - a * R 1
  let c := A 3 - R 3 - a * R 2 - b * R 1
  have hc₀ : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    change |(p.coeff 0 : ℝ)| = 1 at hu
    rcases abs_choice (p.coeff 0 : ℝ) with H|H <;> rw [H] at hu
    · left; exact_mod_cast hu
    · right; exact_mod_cast (show (p.coeff 0 : ℝ) = -1 by linarith)
  have hsq : (p.coeff 0 : ℂ)^2 = 1 := by rcases hc₀ with H|H <;> simp [H]
  have hA (i : ℕ) : (C (f.coeff 0) * f).coeff i = (A i : ℂ) := by simp [A,hc]
  change _ = 1 at hB0
  have hfr0 : f.reverse.coeff 0 = 1 := hB0
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (C ((p.map (algebraMap ℤ ℂ)).coeff 0) * p.map (algebraMap ℤ ℂ)).coeff 0 =
      (p.map (algebraMap ℤ ℂ)).reverse.coeff 0
    rw [← hf, hfr0, coeff_C_mul, hc]
    simpa [pow_two] using hsq
  · rw [← hf,hfr0]
  · rw [← hf,hA,hr]
    push_cast [a,A]
    ring
  · rw [← hf,hA,hr,hr]
    push_cast [a,b,A]
    ring
  · rw [← hf,hA,hr,hr,hr]
    push_cast [a,b,c,A]
    ring
  all_goals
    rw [hr] at ds
    rw [hr,hr] at dt
    rw [hr,hr,hr] at ds3
    rw [hc,hc] at vs
    rw [hc,hc,hc] at vt
    rw [hc,hc,hc,hc] at vs3
    have v₁ : ∑ z ∈ s, z⁻¹ = -(A 1 : ℂ) := by
      push_cast [A]
      linear_combination (p.coeff 0 : ℂ)*vs - (∑ z ∈ s, z⁻¹)*hsq
    rw [hsq,mul_one] at vt
    have v₃ : ∑ z ∈ s, z⁻¹ ^ 3 = -(A 1 : ℂ)^3 + 3*(A 1 : ℂ)*A 2 - 3*A 3 := by
      rcases hc₀ with H|H
      · simp [A,H] at vs3 ⊢
        exact vs3
      · simp [A,H] at vs3 ⊢
        linear_combination -vs3
    have v₂ : ∑ z ∈ s, z⁻¹ ^ 2 = (A 1 : ℂ)^2 - 2*A 2 := by
      push_cast [A]
      linear_combination vt - (p.coeff 1 : ℂ)^2 * hsq
    simp only [Complex.sub_re, Finset.sum_sub_distrib, ← Complex.re_sum]
    first
    | rw [ds,v₁]; simp [a]; ring
    | rw [dt,v₂]; push_cast [a,b]; simp [pow_two,Complex.mul_re]; ring
    | rw [ds3,v₃]; push_cast [a,b,c]; simp [pow_succ,Complex.mul_re]; ring


private theorem positive2 {q u : ℝ} {k : ℤ}
    (hu : 27899/10000 ≤ u) (hq : q < 3) (huq : u ≤ q)
    (h : |(k:ℝ)-(q-1/q-u+1/u)| ≤ q/u-u/q) : q = u := by
  have P : 0 < u := by linarith
  have Q : 0 < q := by linarith
  have hi := PisotM2.pos1 q u (by linarith) hq.le hu (by linarith)
  have hh : 0 < (1-(q-1/q-u+1/u+q/u-u/q))* (q*u) := by
    convert hi using 1
    field_simp [P.ne',Q.ne']
    <;> ring
  have H := (mul_pos_iff_of_pos_right (mul_pos Q P)).mp hh
  by_contra hn
  have huq' := lt_of_le_of_ne huq (Ne.symm hn)
  have hL := (first_bounds (by linarith : 1<u) huq).2.2 huq'
  rw [abs_le] at h
  obtain ⟨hl,hh2⟩ := h
  have l : 0 < (k:ℝ) := by linarith
  have r : (k:ℝ) < 1 := by linarith
  have l' : 0 < k := by exact_mod_cast l
  have r' : k < 1 := by exact_mod_cast r
  omega

private theorem negative2 {q u : ℝ} {a b c : ℤ}
    (hu : 27899/10000 ≤ u) (hq : q < 3) (huq : u ≤ q)
    (h₁ : |(a:ℝ)-(q-1/q+u-1/u)| ≤ q/u-u/q)
    (h₂ : |(2*(b:ℝ)-(a:ℝ)^2)-(q^2-1/q^2-u^2+1/u^2)| ≤ (q/u)^2-(u/q)^2)
    (h₃ : |(3*(c:ℝ)-3*(a:ℝ)*b+(a:ℝ)^3)-(q^3-1/q^3+u^3-1/u^3)| ≤ (q/u)^3-(u/q)^3) :
    a = 5 ∧ b = 13 ∧ (c=39 ∨ c=40) ∧ 29/10 < q := by
  have P : 0 < u := by linarith
  have Q : 0 < q := by linarith
  obtain ⟨lo,hi,_⟩ := first_bounds (by linarith : 1<u) huq
  rw [abs_le] at h₁ h₂ h₃
  have alo : 4 < (a:ℝ) := by
    have h : 4 < 2*u-2/u := by
      apply (lt_of_mul_lt_mul_right _ P.le)
      rw [sub_mul]
      have e : (2/u)*u=2 := by field_simp
      rw [e]
      nlinarith [sq_nonneg (u-1)]
    linarith [h₁.1]
  have ahi : (a:ℝ) < 6 := by linarith [h₁.2, div_pos (by norm_num : (0:ℝ)<2) Q]
  have alo' : 4 < a := by exact_mod_cast alo
  have ahi' : a < 6 := by exact_mod_cast ahi
  have ha : a=5 := by omega
  subst a
  norm_num at h₁ h₂ h₃
  simp only [one_div] at *
  have hU : u ≤ 2851/1000 := by
    by_contra! h
    have hL : 5 < 2*u-2/u := by
      apply (lt_of_mul_lt_mul_right _ P.le)
      rw [sub_mul]
      have e : (2/u)*u=2 := by field_simp
      rw [e]
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*u+2*(2851/1000:ℝ)-5 by linarith)]
    linarith [h₁.1]
  have hlo := sq_lower (by linarith : 1<u) huq
  have hhi := PisotM2.neg2 q u (by linarith) hq.le hu (by linarith)
  have hh : 0 < (2-(q^2-1/q^2-u^2+1/u^2+(q/u)^2-(u/q)^2))*(q^2*u^2) := by
    convert hhi using 1
    field_simp [P.ne',Q.ne']
    <;> ring
  have H := (mul_pos_iff_of_pos_right (show 0 < q^2*u^2 by positivity)).mp hh
  have blo : (0:ℝ) ≤ 2*(b:ℝ)-25 := by simp only [one_div] at hlo; linarith [h₂.1]
  have bhi : 2*(b:ℝ)-25 < 2 := by simp only [one_div] at H; linarith [h₂.2]
  have bl : (0:ℤ) ≤ 2*b-25 := by exact_mod_cast blo
  have bh : 2*b-25 < 2 := by exact_mod_cast bhi
  have hb : b=13 := by omega
  subst b
  have hq' : 29/10 < q := by
    by_contra! h
    have hi := PisotM2.neg2small q u (by linarith) h hu (by linarith)
    have hh : 0 < (1-(q^2-1/q^2-u^2+1/u^2+(q/u)^2-(u/q)^2))*(q^2*u^2) := by
      convert hi using 1
      field_simp [P.ne',Q.ne']
      <;> ring
    have H := (mul_pos_iff_of_pos_right (show 0 < q^2*u^2 by positivity)).mp hh
    norm_num at h₂
    simp only [one_div] at H
    linarith [h₂.2]
  have hi := PisotM2.neg3hi q u hq'.le hq.le hu hU
  have lo := PisotM2.neg3lo q u hq'.le hq.le hu hU
  have hh : 0 < (52-(q^3-1/q^3+u^3-1/u^3+(q/u)^3-(u/q)^3))*(q^3*u^3) := by
    convert hi using 1
    field_simp [P.ne',Q.ne']
    <;> ring
  have ll : 0 < (q^3-1/q^3+u^3-1/u^3-(q/u)^3+(u/q)^3-45)*(q^3*u^3) := by
    convert lo using 1
    field_simp [P.ne',Q.ne']
    <;> ring
  have H := (mul_pos_iff_of_pos_right (show 0 < q^3*u^3 by positivity)).mp hh
  have L := (mul_pos_iff_of_pos_right (show 0 < q^3*u^3 by positivity)).mp ll
  norm_num at h₃
  have cl : (45:ℝ) < 3*(c:ℝ)-70 := by simp only [one_div] at L; linarith [h₃.1]
  have ch : 3*(c:ℝ)-70 < 52 := by simp only [one_div] at H; linarith [h₃.2]
  have cl' : (45:ℤ) < 3*c-70 := by exact_mod_cast cl
  have ch' : 3*c-70 < 52 := by exact_mod_cast ch
  exact ⟨by trivial,by trivial,by omega,hq'⟩


theorem reduce_m2 {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (hq : q < 3) (z : ℂ) (hz : Polynomial.aeval z (minpoly ℚ q) = 0)
    (hzsmall : ‖z‖ < 1) (hWin : 27899/10000 ≤ 1/‖z‖) :
    let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
    let A := C (P.coeff 0) * P
    let B := P.reverse
    29/10 < q ∧ 1/3 ≤ ‖z‖ ∧ z = ((-‖z‖ : ℝ) : ℂ) ∧ ‖P.coeff 0‖ = 1 ∧
    A.coeff 0 = B.coeff 0 ∧ B.coeff 0 = 1 ∧
    A.coeff 1 = B.coeff 1 + 5 ∧
    A.coeff 2 = B.coeff 2 + 5 * B.coeff 1 + 13 ∧
    ∃ b : ℤ, (b=39 ∨ b=40) ∧ A.coeff 3 = B.coeff 3 + 5*B.coeff 2 + 13*B.coeff 1 + (b:ℂ) := by
  classical
  let u := 1/‖z‖
  change 27899/10000 ≤ u at hWin
  have P : 0 < u := by linarith
  have Q : 0 < q := by linarith [h.1]
  have hu₂ : q < u^2 := by nlinarith [sq_nonneg (u-2)]
  have hu₁ : q < 2*u := by linarith
  obtain ⟨nd, hqr, hins, hconst⟩ := root_data h
  let s : Finset ℂ := ⟨(minpoly ℚ q).aroots ℂ,nd⟩
  have hqs : (q:ℂ) ∈ s := hqr
  have hzs : z ∈ s := Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero h.2.1.tower_top,hz⟩
  have hzq : z ≠ (q:ℂ) := by
    rintro rfl; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q] using hzsmall.not_ge (by
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q] using h.1.le)
  let r := (s.erase (q:ℂ)).erase z
  have zR : z ∉ r := Finset.notMem_erase _ _
  have qR : (q:ℂ) ∉ r := by simp [r]
  have sep : s = insert (q:ℂ) (insert z r) := by
    rw [show insert z r = s.erase (q:ℂ) from Finset.insert_erase (Finset.mem_erase.mpr ⟨hzq,hzs⟩),
        Finset.insert_erase hqs]
  have qne : (q:ℂ) ∉ insert z r := by simp [Ne.symm hzq,qR]
  have hnorm := norm_product h.2.1
  have HN : (∏ w ∈ s, ‖w‖) = |((minpoly ℤ q).coeff 0 : ℝ)| := by
    rw [← Complex.norm_prod]
    change ‖s.prod id‖ = _
    rw [← Finset.prod_val]; exact hnorm
  have aPos : 0 < |((minpoly ℤ q).coeff 0 : ℝ)| := by
    exact abs_pos.mpr (by exact_mod_cast hconst)
  have hnz : ∀ w ∈ s, w ≠ 0 := by
    intro w hws hw₀
    rw [Finset.prod_eq_zero hws (by simp [hw₀]), eq_comm] at HN
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (hnz _ hzs)
  have nr : ‖z‖ = 1/u := by simp [u]
  have inside (w) (i : w ∈ r) : 0 < ‖w‖ ∧ ‖w‖ < 1 := by
    obtain ⟨_,hi⟩ := Finset.mem_erase.mp i
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact ⟨norm_pos_iff.mpr (hnz _ mem),hins _ mem ne⟩
  have rs : (∏ w ∈ r, ‖w‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun w hw => (inside w hw).2.le)
  have N := HN
  rw [sep,Finset.prod_insert qne,Finset.prod_insert zR,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q] at N
  have huN : |((minpoly ℤ q).coeff 0 : ℝ)| = 1 := by
    apply absNorm_eq_one hconst P hu₁
    rw [←N, div_eq_mul_inv, ← one_div, ← nr]
    nlinarith [mul_nonneg (mul_nonneg Q.le hn.le) (sub_nonneg.mpr rs)]
  rw [huN] at N
  have prod : ∏ w ∈ r, ‖w‖ = u/q := by
    rw [nr] at N
    field_simp at N ⊢
    linarith
  have uq : u ≤ q := by rw [prod] at rs; exact (div_le_one Q).mp rs
  have pr : ∏ w ∈ r, (1/‖w‖) = q/u := by simp [one_div,Finset.prod_inv_distrib, prod]
  have Im : z.im = 0 := by
    by_contra him
    let g : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
    have HZ : g z ∈ s := Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero h.2.1.tower_top, by
      rw [Polynomial.aeval_algHom_apply, hz,map_zero]⟩
    have NN : ‖g z‖ = ‖z‖ := Complex.norm_conj _
    have n₁ : g z ≠ z := by
      intro he; have hh := congrArg Complex.im he
      change -z.im = z.im at hh
      exact him (by linarith)
    have n₂ : g z ≠ (q:ℂ) := by
      intro he; rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q] at NN; linarith [h.1]
    have hrz : g z ∈ r := Finset.mem_erase.mpr ⟨n₁,Finset.mem_erase.mpr ⟨n₂,HZ⟩⟩
    have hrp : ∏ w ∈ r.erase (g z), ‖w‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun w hi => (inside w (Finset.mem_of_mem_erase hi)).2.le)
    rw [← Finset.mul_prod_erase r (fun w => ‖w‖) hrz,NN] at prod
    have hle : u/q ≤ 1/u := by rw [←prod,←nr]; exact mul_le_of_le_one_right hn.le hrp
    have hh := (div_le_div_iff₀ Q P).mp hle
    nlinarith
  obtain ⟨a,b₂,c₂,ha,hb,hc,he⟩ := trace_integers h s rfl hnz huN
  obtain ⟨k,l,m,hA0,hB0,hA1,hA2,hA3,hk,hl2,hm⟩ := trace_rat_coeffs h s rfl hnz huN
  have hl3 := total_losses3 r (q/u) (fun w i => ⟨(inside w i).1,(inside w i).2.le⟩) pr ((div_lt_iff₀ P).mpr hu₁)
  rw [one_div, ← inv_pow, inv_div] at hl3
  have hl := total_losses r (q/u) (fun w i => ⟨(inside w i).1,(inside w i).2.le⟩) pr ((div_lt_iff₀ P).mpr hu₁)
  rw [one_div_div, one_div, ← inv_pow, inv_div] at hl
  obtain ⟨L,K,J⟩ := hl
  have Z : z = (z.re:ℂ) := Complex.ext rfl (by simpa using Im)
  have normre : ‖z‖ = |z.re| := by conv_lhs => rw [Z,Complex.norm_real,Real.norm_eq_abs]
  rw [sep,Finset.sum_insert qne,Finset.sum_insert zR] at ha hk hl2 hm
  by_cases sign : 0 ≤ z.re
  · have zp : z = ((1/u:ℝ):ℂ) := Z.trans (by rw [←nr,normre,abs_of_nonneg sign])
    rw [zp] at hk ha
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re, inv_div, div_one] at hk ha
    have eq : q = u := positive2 hWin hq uq (k := k) (by
      rwa [show (k:ℝ)-(q-1/q-u+1/u) = (∑ w ∈ r, (w-w⁻¹).re) by rw [←hk]; ring])
    have rem : r = ∅ := by
      by_contra hr
      have ⟨w,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hr
      have rest : ∏ v ∈ r.erase w, ‖v‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun v i => (inside v (Finset.mem_of_mem_erase i)).2.le)
      rw [←Finset.mul_prod_erase r _ hi, eq, div_self P.ne'] at prod
      nlinarith [mul_le_of_le_one_right (inside w hi).1.le rest,(inside w hi).2]
    simp [rem] at ha
    have sum : q+1/q=(a:ℝ) := by simpa [←eq] using ha
    have low : (3:ℝ) < q+1/q := by
      rw [eq]
      apply (lt_of_mul_lt_mul_right _ P.le)
      have e : (1/u)*u=1 := by field_simp
      rw [add_mul,e]
      nlinarith only [hWin, sq_nonneg (u-27899/10000)]
    have high : q+1/q < 4 := by linarith only [hq, (div_lt_one Q).mpr h.1]
    rw [sum] at low high
    exfalso
    have l : 3<a := by exact_mod_cast low
    have v : a<4 := by exact_mod_cast high
    omega

  · have zn : z = ((-(1/u):ℝ):ℂ) := Z.trans (by rw [←nr,normre,abs_of_neg (lt_of_not_ge sign),neg_neg])
    rw [zn] at hk hl2 hm
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re,
      inv_neg,inv_div,div_one,neg_sq] at hk hl2 hm
    have B : (k:ℝ)-(q-1/q+u-1/u) = ∑ w ∈ r, (w-w⁻¹).re := by rw [←hk]; ring
    have C : 2*(l:ℝ)-(k:ℝ)^2-(q^2-1/q^2-u^2+1/u^2) = ∑ w ∈ r, (w^2-w⁻¹^2).re := by rw [←hl2]; ring
    have D : 3*(m:ℝ)-3*(k:ℝ)*l+(k:ℝ)^3-(q^3-1/q^3+u^3-1/u^3) = ∑ w ∈ r, (w^3-w⁻¹^3).re := by rw [←hm]; ring
    obtain ⟨rfl,rfl,hm',hq'⟩ := negative2 hWin hq uq (by rwa [B]) (by rwa [C]) (by rwa [D])
    refine ⟨hq', ?_, by simpa [nr] using zn, ?_,hA0,hB0,?_,?_,m,hm',?_⟩
    · rw [nr]
      exact one_div_le_one_div_of_le P (by linarith)
    · rw [Polynomial.coeff_map]
      simpa [Complex.norm_real,Real.norm_eq_abs] using huN
    · norm_num at hA1 ⊢; exact hA1
    · norm_num at hA2 ⊢; exact hA2
    · norm_num at hA3 ⊢; exact hA3

end PisotM2Trace
