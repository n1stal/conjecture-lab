module
public import WrongLimitBase

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal

/-- The positive spacing of the evenly spaced midpoint nodes. -/
theorem grid_spacing (j : ℕ) {i k : Fin (j+1)} (hik : i ≠ k) :
    2 / ((j+1:ℕ):ℝ) ≤ dist (grid j i:ℝ) (grid j k:ℝ) := by
  have hN : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
  have hv : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hm (i k : Fin (j+1)) (h : i.val < k.val) :
      2 / ((j+1:ℕ):ℝ) ≤ (grid j k:ℝ) - (grid j i:ℝ) := by
    have hh : (i.val:ℝ)+1 ≤ (k.val:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    rw [grid_val, grid_val]
    have hd : (2:ℝ)/((j+1:ℕ):ℝ) ≤
        (2*(k.val:ℝ)+1)/((j+1:ℕ):ℝ) -
          (2*(i.val:ℝ)+1)/((j+1:ℕ):ℝ) := by
      rw [← sub_div]
      exact (div_le_div_iff_of_pos_right hN).2 (by linarith)
    linarith
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hv with h | h
  · linarith [hm i k h, neg_le_abs ((grid j i:ℝ)-(grid j k:ℝ))]
  · exact (hm k i h).trans (le_abs_self _)

/-- A squared Lagrange basis polynomial, damped by a high power of a
quadratic peak, is small away from its midpoint and bounded near it.
The radius may be made arbitrarily small. -/
theorem single_grid_peak (f : C(Interval, ℝ))
    (hf : ∀ x, 1 < f x ∧ f x < 3) (j : ℕ) (i : Fin (j+1))
    {e rmax : ℝ} (he : 0 < e) (hrmax : 0 < rmax) :
    ∃ (Q : Polynomial ℝ) (r : ℝ), 0 < r ∧ r ≤ rmax ∧
      (∀ k : Fin (j+1), Q.eval (grid j k:ℝ) =
        if k = i then f (grid j k) else 0) ∧
      (∀ x : Interval, 0 ≤ Q.eval (x:ℝ)) ∧
      (∀ x : Interval, dist (x:ℝ) (grid j i:ℝ) < r → Q.eval (x:ℝ) ≤ 6) ∧
      (∀ x : Interval, r ≤ dist (x:ℝ) (grid j i:ℝ) → Q.eval (x:ℝ) ≤ e) := by
  let q : ℝ := grid j i
  let L : Polynomial ℝ :=
    Lagrange.basis Finset.univ (fun k : Fin (j+1) => (grid j k:ℝ)) i
  have hself : L.eval q = 1 := by
    exact Lagrange.eval_basis_self (grid_real_injective j).injOn (Finset.mem_univ i)
  have hother (k : Fin (j+1)) (hk : k ≠ i) : L.eval (grid j k:ℝ) = 0 :=
    Lagrange.eval_basis_of_ne
      (v := fun k : Fin (j+1) => (grid j k:ℝ)) hk.symm (Finset.mem_univ k)
  have hcont : ContinuousAt (fun x : ℝ => L.eval x) q :=
    L.continuous.continuousAt
  obtain ⟨r₀, hr₀, hloc⟩ :=
    Metric.continuousAt_iff.mp hcont (1/4) (by norm_num)
  let r : ℝ := min 1 (min rmax r₀)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hrmax hr₀)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrcap : r ≤ rmax := (min_le_right _ _).trans (min_le_left _ _)
  have hrsmall : r ≤ r₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsnear (x : ℝ) (hx : dist x q < r) : (L.eval x)^2 ≤ 2 := by
    have h := hloc (hx.trans_le hrsmall)
    rw [Real.dist_eq, hself] at h
    have h' := abs_lt.mp h
    have hb : (L.eval x)^2 ≤ (5/4:ℝ)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    norm_num at hb
    linarith
  have hLcont : ContinuousOn (fun x : ℝ => (L.eval x)^2)
      (Set.Icc (-1:ℝ) 1) := (L.continuous.pow 2).continuousOn
  obtain ⟨b, _hb, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) hLcont
  let B : ℝ := (L.eval b)^2
  have hB : 0 ≤ B := sq_nonneg _
  have hLbound (x : Interval) : (L.eval (x:ℝ))^2 ≤ B :=
    isMaxOn_iff.mp hmax _ x.property
  let v : ℝ := 1 - r^2/4
  have hv0 : 0 ≤ v := by
    have hsq := sq_le_sq' (a := r) (b := 1) (by linarith) hr1
    dsimp [v]
    nlinarith
  have hv1 : v < 1 := by
    have hrs : 0 < r^2 := pow_pos hr _
    dsimp [v]
    linarith
  have ht : Tendsto (fun m : ℕ => (3*B)*v^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv1).const_mul (3*B)
  obtain ⟨m, hm⟩ := (ht.eventually (Iio_mem_nhds he)).exists
  have hpow : (3*B)*v^m ≤ e := le_of_lt hm
  let Q : Polynomial ℝ :=
    C (f (grid j i)) * L^2 * (1 - C (1/4:ℝ)*(X - C q)^2)^m
  have heval (x : ℝ) : Q.eval x =
      f (grid j i) * (L.eval x)^2 * (1 - (1/4:ℝ)*(x-q)^2)^m := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have hp (x : Interval) : 0 ≤ 1 - (1/4:ℝ)*((x:ℝ)-q)^2 := by
    have hq := (grid j i).property
    change -1 ≤ q ∧ q ≤ 1 at hq
    have hxx := x.property
    change -1 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 1 at hxx
    have hd : ((x:ℝ)-q)^2 ≤ (2:ℝ)^2 :=
      sq_le_sq' (by linarith [hxx.1, hq.2]) (by linarith [hxx.2, hq.1])
    nlinarith
  have hp1 (x : Interval) : 1 - (1/4:ℝ)*((x:ℝ)-q)^2 ≤ 1 := by
    nlinarith [sq_nonneg ((x:ℝ)-q)]
  have hpv (x : Interval) (hx : r ≤ dist (x:ℝ) q) :
      1 - (1/4:ℝ)*((x:ℝ)-q)^2 ≤ v := by
    rw [Real.dist_eq] at hx
    have hsq : r^2 ≤ ((x:ℝ)-q)^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_pos hr] using hx)
    dsimp [v]
    linarith
  have hf0 : 0 ≤ f (grid j i) := by linarith [(hf (grid j i)).1]
  have hf3 : f (grid j i) ≤ 3 := (hf (grid j i)).2.le
  refine ⟨Q, r, hr, hrcap, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [heval]
    by_cases hk : k = i
    · subst k
      change f (grid j i) * (L.eval q)^2 * (1 - (1/4:ℝ)*(q-q)^2)^m = _
      simp [hself]
    · rw [hother k hk, ite_eq_right hk]
      simp
  · intro x
    rw [heval]
    exact mul_nonneg (mul_nonneg hf0 (sq_nonneg _)) (pow_nonneg (hp x) _)
  · intro x hx
    rw [heval]
    have hloc' : (L.eval (x:ℝ))^2 ≤ 2 := hsnear _ hx
    have hfirst : f (grid j i) * (L.eval (x:ℝ))^2 ≤ 6 := by
      calc
        _ ≤ 3*2 := mul_le_mul hf3 hloc' (sq_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    calc
      _ ≤ 6*1 := mul_le_mul hfirst (pow_le_one₀ (hp x) (hp1 x))
        (pow_nonneg (hp x) _) (by norm_num)
      _ = 6 := by norm_num
  · intro x hx
    rw [heval]
    calc
      _ ≤ (3*B)*v^m := mul_le_mul
        (mul_le_mul hf3 (hLbound x) (sq_nonneg _) (by norm_num))
        (pow_le_pow_left₀ (hp x) (hpv x hx) _) (pow_nonneg (hp x) _)
        (mul_nonneg (by norm_num) hB)
      _ ≤ e := hpow

/-- One finite row of exact interpolation, with a polynomial bounded by seven
on the full interval and at most ε off a measurable set of measure ≤ ε. -/
theorem exists_peak_row (f : C(Interval, ℝ))
    (hf : ∀ x, 1 < f x ∧ f x < 3) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (P : Polynomial ℝ) (U : Set ℝ),
      (∀ i : Fin (j+1), P.eval (grid j i:ℝ) = f (grid j i)) ∧
      (MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε) ∧
      (∀ x : Interval, (x:ℝ) ∉ U → |P.eval (x:ℝ)| ≤ ε) ∧
      (∀ x : Interval, |P.eval (x:ℝ)| ≤ 7) := by
  let N : ℝ := ((j+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let e : ℝ := ε/N
  let rmax : ℝ := ε/(2*N)
  have he : 0 < e := div_pos hε hN
  have hrmax : 0 < rmax := by dsimp [rmax]; positivity
  choose Q r hr hrcap hnode hnonneg hnear hfar using
    fun i : Fin (j+1) => single_grid_peak f hf j i he hrmax
  let P : Polynomial ℝ := ∑ i : Fin (j+1), Q i
  let U : Set ℝ := ⋃ i : Fin (j+1), Metric.ball (grid j i:ℝ) (r i)
  have heN : N*e = ε := by
    dsimp [e]
    field_simp [hN.ne']
  have hr2 : 2*rmax = ε/N := by
    dsimp [rmax]
    field_simp [hN.ne']
  have hdisjoint (x : ℝ) (i k : Fin (j+1)) (hik : i ≠ k)
      (hi : dist x (grid j i:ℝ) < r i)
      (hk : dist x (grid j k:ℝ) < r k) : False := by
    have ht := dist_triangle (grid j i:ℝ) x (grid j k:ℝ)
    rw [dist_comm (grid j i:ℝ) x] at ht
    have hs := grid_spacing j hik
    change 2/N ≤ _ at hs
    have hh : ε/N < 2/N := (div_lt_div_iff_of_pos_right hN).2 (by linarith)
    linarith [hrcap i, hrcap k]
  have heval (x : ℝ) : P.eval x = ∑ i : Fin (j+1), (Q i).eval x :=
    Polynomial.eval_finsetSum _ _ _
  have hpnonneg (x : Interval) : 0 ≤ P.eval (x:ℝ) := by
    rw [heval]
    exact Finset.sum_nonneg fun i _ => hnonneg i x
  have hallsmall (x : Interval)
      (hx : ∀ i : Fin (j+1), r i ≤ dist (x:ℝ) (grid j i:ℝ)) :
      P.eval (x:ℝ) ≤ ε := by
    rw [heval]
    calc
      _ ≤ ∑ i : Fin (j+1), e := Finset.sum_le_sum fun i _ => hfar i x (hx i)
      _ = N*e := by simp [N, nsmul_eq_mul]
      _ = ε := heN
  refine ⟨P, U, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [heval, Finset.sum_eq_single i]
    · rw [hnode i i, ite_eq_left rfl]
    · intro k _ hk
      rw [hnode k i, ite_eq_right hk.symm]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · exact MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet
  · calc
      volume U ≤ ∑' i : Fin (j+1), volume (Metric.ball (grid j i:ℝ) (r i)) :=
        measure_iUnion_le _
      _ = ∑ i : Fin (j+1), ENNReal.ofReal (2*r i) := by
        rw [tsum_fintype]
        simp only [Real.volume_ball]
      _ ≤ ∑ i : Fin (j+1), ENNReal.ofReal (ε/N) := Finset.sum_le_sum
        fun i _ => ENNReal.ofReal_le_ofReal (by linarith [hrcap i])
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (s := Finset.univ) (f := fun _ : Fin (j+1) => ε/N)
          (fun _ _ => div_nonneg hε.le hN.le)]
        congr 1
        simpa [N, e, nsmul_eq_mul] using heN
  · intro x hx
    rw [abs_of_nonneg (hpnonneg x)]
    apply hallsmall x
    intro i
    apply le_of_not_gt
    intro hi
    apply hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro x
    rw [abs_of_nonneg (hpnonneg x)]
    by_cases hx : ∃ i : Fin (j+1), dist (x:ℝ) (grid j i:ℝ) < r i
    · obtain ⟨i, hi⟩ := hx
      have hrest : ∑ k ∈ Finset.univ.erase i, (Q k).eval (x:ℝ) ≤ ε := by
        calc
          _ ≤ ∑ k ∈ Finset.univ.erase i, e := Finset.sum_le_sum fun k hk =>
            hfar k x (le_of_not_gt fun h => hdisjoint _ k i (Finset.mem_erase.mp hk).1 h hi)
          _ ≤ ∑ _k : Fin (j+1), e := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) (fun _ _ _ => he.le)
          _ = N*e := by simp [N, nsmul_eq_mul]
          _ = ε := heN
      rw [heval, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      linarith [hnear i x hi]
    · have h := hallsmall x (fun i => le_of_not_gt (fun hi => hx ⟨i, hi⟩))
      linarith

/-- Exact midpoint interpolation by bounded polynomials concentrated on
a summable sequence of measurable exceptional sets. -/
theorem exists_peak_polynomials (f : C(Interval, ℝ))
    (hf : ∀ x, 1 < f x ∧ f x < 3) :
    ∃ (P : ℕ → Polynomial ℝ) (U : ℕ → Set ℝ),
      (∀ j i, (P j).eval (grid j i:ℝ) = f (grid j i)) ∧
      (∀ j, MeasurableSet (U j) ∧ volume (U j) ≤ ENNReal.ofReal ((1/2:ℝ)^(j+1))) ∧
      (∀ (j : ℕ) (x : Interval), (x:ℝ) ∉ U j → |(P j).eval (x:ℝ)| ≤ (1/2:ℝ)^(j+1)) ∧
      (∀ (j : ℕ) (x : Interval), |(P j).eval (x:ℝ)| ≤ 7) := by
  have h (j : ℕ) := exists_peak_row f hf j
    (ε := (1/2:ℝ)^(j+1)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  choose P U hnode hmeasure hout hbound using h
  exact ⟨P, U, hnode, hmeasure, hout, hbound⟩

end TuranErdos1980
