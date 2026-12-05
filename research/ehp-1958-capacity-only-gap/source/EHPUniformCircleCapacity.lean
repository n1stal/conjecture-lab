module
public import EHPUniformBase
public import GHRAOneFekete
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GHRAOne
open Polynomial Filter Set Finset Bornology
open scoped BigOperators Classical Topology

/-- Adding a new first coordinate multiplies the ordered Vandermonde
gap product by the square of its product of distances to the old tuple. -/
theorem orderedGapProduct_cons {n : ℕ} (y : ℂ) (x : Fin n → ℂ) :
    orderedGapProduct (Fin.cons y x) =
      (∏ i : Fin n, dist y (x i))^2 * orderedGapProduct x := by
  have hrow0 :
      (∏ j : Fin (n+1), if (0 : Fin (n+1)) = j then 1 else
        dist ((Fin.cons y x : Fin (n+1) → ℂ) 0) ((Fin.cons y x : Fin (n+1) → ℂ) j)) =
        ∏ j : Fin n, dist y (x j) := by
    rw [Fin.prod_univ_succ]
    simp
    apply Finset.prod_congr rfl
    intro j _
    exact if_neg (Ne.symm (Fin.succ_ne_zero j))
  have hrow (i : Fin n) :
      (∏ j : Fin (n+1), if i.succ = j then 1 else
        dist ((Fin.cons y x : Fin (n+1) → ℂ) i.succ) ((Fin.cons y x : Fin (n+1) → ℂ) j)) =
        dist (x i) y * ∏ j : Fin n, if i=j then 1 else dist (x i) (x j) := by
    rw [Fin.prod_univ_succ]
    simp
  unfold orderedGapProduct
  rw [Fin.prod_univ_succ, hrow0]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib]
  have he : (∏ i : Fin n, dist (x i) y) = ∏ i : Fin n, dist y (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact dist_comm _ _
  rw [he]
  ring

/-- The maximum modulus principle for the reciprocal polynomial
allows a new unit-circle point whose product of distances to any
given finite tuple is at least one. This proves the lower
transfinite-diameter bound without any trigonometric computation. -/
theorem exists_unitCircle_distance_product_ge_one {n : ℕ} (x : Fin n → ℂ) :
    ∃ y : ℂ, ‖y‖ = 1 ∧ 1 ≤ ∏ i : Fin n, dist y (x i) := by
  let q : Polynomial ℂ := ∏ i : Fin n, (1 - C (x i) * X)
  have hqcont : Continuous (fun z : ℂ => ‖q.eval z‖) := q.continuous.norm
  obtain ⟨w,hw,hmax⟩ := unitCircle_compact.exists_isMaxOn unitCircle_nonempty hqcont.continuousOn
  have hw1 : ‖w‖ = 1 := hw
  have hwne : w ≠ 0 := by
    intro he
    rw [he,norm_zero] at hw1
    norm_num at hw1
  have hbd : ∀ z ∈ frontier (Metric.ball (0:ℂ) 1), ‖q.eval z‖ ≤ ‖q.eval w‖ := by
    intro z hz
    apply hmax
    have hz' := Metric.frontier_ball_subset_sphere hz
    simpa [unitCircleSet,circleSet,Metric.sphere,dist_zero_right] using hz'
  have hd : DifferentiableOn ℂ q.eval (closure (Metric.ball (0:ℂ) 1)) :=
    q.differentiable.differentiableOn
  have h0 := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)) hd.diffContOnCl hbd
    (subset_closure (Metric.mem_ball_self (by norm_num : (0:ℝ)<1)))
  have hq0 : q.eval 0 = 1 := by simp [q,Polynomial.eval_prod]
  rw [hq0,norm_one] at h0
  let y : ℂ := w⁻¹
  have hy : ‖y‖ = 1 := by simp [y,norm_inv,hw1]
  refine ⟨y,hy,?_⟩
  have heval : q.eval w = ∏ i : Fin n, (1-x i*w) := by
    simp [q,Polynomial.eval_prod]
  rw [heval,norm_prod] at h0
  have hprod : (∏ i : Fin n, ‖1-x i*w‖) = ∏ i : Fin n, dist y (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    have he : 1-x i*w = w*(y-x i) := by
      dsimp [y]
      rw [mul_sub,mul_inv_cancel₀ hwne]
      ring
    rw [he,norm_mul,hw1,one_mul,dist_eq_norm]
  rwa [hprod] at h0

theorem exists_unitCircle_tuple_ge_one (n : ℕ) :
    ∃ x : Fin n → ℂ, (∀ i, ‖x i‖ = 1) ∧ 1 ≤ orderedGapProduct x := by
  induction n with
  | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [orderedGapProduct]⟩
  | succ n ih =>
      obtain ⟨x,hx,hprod⟩ := ih
      obtain ⟨y,hy,hnew⟩ := exists_unitCircle_distance_product_ge_one x
      refine ⟨Fin.cons y x,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hy
        · simpa using hx j
      · rw [orderedGapProduct_cons]
        have hsq : 1 ≤ (∏ i : Fin n, dist y (x i))^2 := by
          simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hnew 2
        simpa using mul_le_mul hsq hprod (by norm_num : (0:ℝ) ≤ 1)
          (sq_nonneg (∏ i : Fin n, dist y (x i)))

def upperGapProduct {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then dist (x i) (x j) else 1

def lowerGapProduct {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i then dist (x i) (x j) else 1

theorem orderedGapProduct_split {n : ℕ} (x : Fin n → ℂ) :
    orderedGapProduct x = upperGapProduct x * lowerGapProduct x := by
  unfold orderedGapProduct upperGapProduct lowerGapProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j
    simp
  · rcases lt_or_gt_of_ne hij with h | h
    · simp [h,hij,not_lt_of_ge h.le]
    · simp [h,hij,not_lt_of_ge h.le]

theorem lowerGapProduct_eq_upper {n : ℕ} (x : Fin n → ℂ) :
    lowerGapProduct x = upperGapProduct x := by
  unfold lowerGapProduct upperGapProduct
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i<j
  · simp [h, dist_comm (x j) (x i)]
  · simp [h]

theorem upperGapProduct_eq_det_norm {n : ℕ} (x : Fin n → ℂ) :
    upperGapProduct x = ‖(Matrix.vandermonde x).det‖ := by
  unfold upperGapProduct
  rw [Matrix.det_vandermonde, norm_prod]
  simp_rw [norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hF : Finset.univ.filter (fun j : Fin n => i<j) = Finset.Ioi i := by
    ext j
    simp
  rw [← hF, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i<j
  · simp [h,dist_eq_norm,norm_sub_rev]
  · simp [h]

theorem orderedGapProduct_eq_det_sq {n : ℕ} (x : Fin n → ℂ) :
    orderedGapProduct x = ‖(Matrix.vandermonde x).det‖^2 := by
  rw [orderedGapProduct_split,lowerGapProduct_eq_upper,upperGapProduct_eq_det_norm,pow_two]

/-- A Leibniz determinant bound by n! is sufficient for the
transfinite diameter. No Hadamard inequality is needed. -/
theorem unitCircle_product_upper {n : ℕ} (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖=1) :
    orderedGapProduct x ≤ ((n:ℝ)^n)^2 := by
  have hb : ∀ i j : Fin n,
      NormedField.toAbsoluteValue ℂ ((Matrix.vandermonde x) i j) ≤ (1:ℝ) := by
    intro i j
    change ‖(Matrix.vandermonde x) i j‖ ≤ 1
    simp [Matrix.vandermonde_apply,norm_pow,hx]
  have hd : ‖(Matrix.vandermonde x).det‖ ≤ (n.factorial:ℝ) := by
    simpa [NormedField.toAbsoluteValue,nsmul_eq_mul] using
      (Matrix.det_le (A := Matrix.vandermonde x)
        (abv := NormedField.toAbsoluteValue ℂ) (x := (1:ℝ)) hb)
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by
    exact_mod_cast Nat.factorial_le_pow n
  rw [orderedGapProduct_eq_det_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans hf) 2

theorem unitCircle_log_bounds (n : ℕ) :
    0 < transfiniteDiameter unitCircleSet n ∧
    0 ≤ Real.log (transfiniteDiameter unitCircleSet n) ∧
    Real.log (transfiniteDiameter unitCircleSet n) ≤
      2*Real.log ((n:ℝ)+2)/((n:ℝ)+1) := by
  obtain ⟨x,hx,hmax⟩ := exists_fekete unitCircle_compact unitCircle_nonempty n
  obtain ⟨y,hy,hprod⟩ := exists_unitCircle_tuple_ge_one (n+2)
  let y' : Fin (n+2) → unitCircleSet := fun i => ⟨y i,hy i⟩
  have hlo : 1 ≤ diameterProduct n x := by
    apply le_trans _ (hmax y')
    change 1 ≤ orderedGapProduct y
    exact hprod
  have hpos : 0 < diameterProduct n x := zero_lt_one.trans_le hlo
  have hup : diameterProduct n x ≤ (((n+2:ℕ):ℝ)^(n+2))^2 := by
    rw [← orderedGapProduct_eq_diameterProduct n x]
    exact unitCircle_product_upper (fun i => (x i:ℂ)) (fun i => (x i).property)
  have hdpos : 0 < transfiniteDiameter unitCircleSet n := by
    rw [transfiniteDiameter,←hx]
    exact Real.rpow_pos_of_pos hpos _
  refine ⟨hdpos,?_,?_⟩
  · rw [transfiniteDiameter,←hx,Real.log_rpow hpos]
    exact mul_nonneg (by positivity) (Real.log_nonneg hlo)
  · have hlog := Real.log_le_log hpos hup
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    have hlog' : Real.log (diameterProduct n x) ≤
        2*((n:ℝ)+2)*Real.log ((n:ℝ)+2) := by
      linarith
    rw [transfiniteDiameter,←hx,Real.log_rpow hpos]
    calc
      _ ≤ (1/(((n:ℝ)+2)*((n:ℝ)+1))) *
          (2*((n:ℝ)+2)*Real.log ((n:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = _ := by field_simp <;> ring

/-- The actual transfinite diameter of the literal unit circle is one. -/
theorem unitCircle_capacityOne : CapacityOne unitCircleSet := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
    convert H using 1
    ext n
    norm_num [Function.comp_def,Nat.cast_add]
  have hzero : Tendsto (fun n : ℕ => 2*Real.log ((n:ℝ)+2)/((n:ℝ)+1))
      atTop (𝓝 0) := by
    have H := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hNat).const_mul 2
    convert H using 1
    · ext n
      simp only [Function.comp_def,pow_one,one_mul]
      ring
    · norm_num
  have hlog : Tendsto (fun n : ℕ => Real.log (transfiniteDiameter unitCircleSet n))
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => (unitCircle_log_bounds n).2.1))
      (Eventually.of_forall (fun n => (unitCircle_log_bounds n).2.2)) hzero
  unfold CapacityOne
  apply (Real.tendsto_exp_nhds_zero_nhds_one.comp hlog).congr
  intro n
  exact Real.exp_log (unitCircle_log_bounds n).1

end GHRAOne
