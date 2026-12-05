module
public import WrongLimitDistributionCount

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Finset Set Filter
open scoped BigOperators Topology Classical

/-- Midpoint grids approximate all points, including both endpoints, with
half the cell width. -/
theorem grid_near (j : ℕ) (x : Interval) :
    ∃ i : Fin (j+1), dist x (grid j i) ≤ 1/((j+1:ℕ):ℝ) := by
  let m : ℝ := ((j+1:ℕ):ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  let y : ℝ := ((x:ℝ)+1)/2*m
  have hxy := x.property
  have hy : 0 ≤ y := mul_nonneg (by linarith [hxy.1]) hm.le
  have hym : y ≤ m := by
    dsimp [y]
    exact (mul_le_mul_of_nonneg_right (show ((x:ℝ)+1)/2 ≤ 1 by linarith [hxy.2]) hm.le).trans_eq (one_mul _)
  let k := ⌊y⌋₊
  have hkle : (k:ℝ) ≤ y := Nat.floor_le hy
  have hky : y < (k:ℝ)+1 := Nat.lt_floor_add_one y
  let i : Fin (j+1) := ⟨min k j,by omega⟩
  have hilo : (i.val:ℝ) ≤ y := by
    have hi : i.val ≤ k := min_le_left _ _
    exact (show (i.val:ℝ) ≤ k by exact_mod_cast hi).trans hkle
  have hihi : y ≤ (i.val:ℝ)+1 := by
    by_cases hk : k ≤ j
    · change y ≤ ((min k j:ℕ):ℝ)+1
      rw [min_eq_left hk]
      exact hky.le
    · change y ≤ ((min k j:ℕ):ℝ)+1
      rw [min_eq_right (by omega : j ≤ k)]
      simpa [m,Nat.cast_add,Nat.cast_one] using hym
  refine ⟨i,?_⟩
  change dist (x:ℝ) (grid j i:ℝ) ≤ 1/m
  rw [Real.dist_eq,grid_val]
  change |(x:ℝ)-(-1+(2*(i.val:ℝ)+1)/m)| ≤ 1/m
  have he : (x:ℝ)-(-1+(2*(i.val:ℝ)+1)/m) =
      (2*y-2*(i.val:ℝ)-1)/m := by
    dsimp [y]
    field_simp [hm.ne']; ring
  rw [he,abs_div,abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Uniform bound on the empirical CDF discrepancy of a row whose nodes
are individually within half a coarse cell of their cyclic centers. -/
theorem grid_cdf_bound (X : Rows) (j n : ℕ) (a : ℝ)
    (ha : a ∈ Set.Icc (-1:ℝ) 1)
    (hsize : (j+1)^2 ≤ n+1)
    (hclose : ∀ i : Fin (n+1), dist (X n i) (grid j (centerIndex j n i)) <
      1/((j+1:ℕ):ℝ)) :
    |((Finset.univ.filter (fun i : Fin (n+1) => (X n i:ℝ) ≤ a)).card:ℝ) /
      ((n+1:ℕ):ℝ) - (a+1)/2| ≤ 5/((j+1:ℕ):ℝ) := by
  classical
  let N := n+1
  let m := j+1
  let q := N/m
  let t := (a+1)/2
  let y := t*(m:ℝ)
  let k := ⌊y⌋₊
  let K := min (k+1) m
  let c := (Finset.univ.filter (fun i : Fin (n+1) => (X n i:ℝ) ≤ a)).card
  have hm : (0:ℝ) < m := by dsimp [m]; positivity
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [ha.1]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [ha.2]
  have hy0 : 0 ≤ y := mul_nonneg ht0 hm.le
  have hym : y ≤ (m:ℝ) := by
    dsimp [y]
    simpa using mul_le_mul_of_nonneg_right ht1 hm.le
  have hky : (k:ℝ) ≤ y := Nat.floor_le hy0
  have hyk : y < (k:ℝ)+1 := Nat.lt_floor_add_one y
  have hkm : k ≤ m := by exact_mod_cast (hky.trans hym)
  have hKm : K ≤ m := min_le_right _ _
  have hKk : K ≤ k+1 := min_le_left _ _
  have hrange : ∀ i : Fin (n+1), i.val%m < m :=
    fun i => Nat.mod_lt _ (by dsimp [m]; omega)
  have hdist : ∀ i : Fin (n+1),
      |(X n i:ℝ)-(-1+(2*((i.val%m:ℕ):ℝ)+1)/(m:ℝ))| < 1/(m:ℝ) := by
    intro i
    have h := hclose i
    change dist (X n i:ℝ) (grid j (centerIndex j n i):ℝ) < 1/(m:ℝ) at h
    rw [Real.dist_eq,grid_val,centerIndex_val] at h
    exact h
  have hlower : (Finset.univ.filter (fun i : Fin (n+1) => i.val%m < k)) ⊆
      Finset.univ.filter (fun i : Fin (n+1) => (X n i:ℝ) ≤ a) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    have hr : ((i.val%m:ℕ):ℝ)+1 ≤ k := by
      exact_mod_cast (show i.val%m+1 ≤ k by omega)
    have hra : 2*((i.val%m:ℕ):ℝ)+2 ≤ (a+1)*(m:ℝ) := by
      dsimp [y,t] at hky
      linarith
    have hd : (2*((i.val%m:ℕ):ℝ)+2)/(m:ℝ) ≤ a+1 := (div_le_iff₀ hm).2 hra
    have he : (2*((i.val%m:ℕ):ℝ)+1)/(m:ℝ)+1/(m:ℝ) =
        (2*((i.val%m:ℕ):ℝ)+2)/(m:ℝ) := by ring
    have hh := (abs_lt.mp (hdist i)).2
    linarith
  have hupper : (Finset.univ.filter (fun i : Fin (n+1) => (X n i:ℝ) ≤ a)) ⊆
      Finset.univ.filter (fun i : Fin (n+1) => i.val%m < K) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    have hdist' := (abs_lt.mp (hdist i)).1
    have hlt : (2*((i.val%m:ℕ):ℝ))/(m:ℝ) < a+1 := by
      have he : (2*((i.val%m:ℕ):ℝ)+1)/(m:ℝ)-1/(m:ℝ) =
          2*((i.val%m:ℕ):ℝ)/(m:ℝ) := by ring
      linarith
    have hr : ((i.val%m:ℕ):ℝ) < y := by
      have h := (div_lt_iff₀ hm).1 hlt
      dsimp [y,t]
      linarith
    have hrk : i.val%m < k+1 := by
      exact_mod_cast (hr.trans hyk)
    exact lt_min hrk (hrange i)
  have hlo : q*k ≤ c := (cyclicCount_bounds n j k hkm).1.trans
    (Finset.card_le_card hlower)
  have hhi0 : c ≤ (q+1)*K := (Finset.card_le_card hupper).trans
    (cyclicCount_bounds n j K hKm).2
  have hhi : c ≤ (q+1)*(k+1) := hhi0.trans (Nat.mul_le_mul_left _ hKk)
  have hMq : (m:ℝ)*(q:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show m*q ≤ N by dsimp [q]; simpa [Nat.mul_comm] using Nat.div_mul_le_self N m)
  have hrem : (N:ℝ)-(m:ℝ)*(q:ℝ) ≤ (m:ℝ) := by
    have h : ((N%m:ℕ):ℝ)+(m:ℝ)*(q:ℝ) = (N:ℝ) := by
      exact_mod_cast (show N%m+m*q = N from Nat.mod_add_div _ _)
    have hlt : ((N%m:ℕ):ℝ) < (m:ℝ) := by exact_mod_cast Nat.mod_lt N (show 0<m by dsimp [m]; omega)
    linarith
  have hsq : (m:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast hsize
  have hmone : (1:ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hmN : (m:ℝ) ≤ N := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmone) hm.le]
  have hqN : (q:ℝ)/(N:ℝ) ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ hN hm).2
    simpa [mul_comm] using hMq
  have hmNR : (m:ℝ)/(N:ℝ) ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ hN hm).2
    simpa [pow_two] using hsq
  have hNR : (1:ℝ)/(N:ℝ) ≤ 1/(m:ℝ) := by
    exact (div_le_div_iff₀ hN hm).2 (by simpa using hmN)
  have hkl : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have hcq : (q:ℝ)*(k:ℝ) ≤ (c:ℝ) := by exact_mod_cast hlo
  have hcq' : (c:ℝ) ≤ ((q:ℝ)+1)*((k:ℝ)+1) := by exact_mod_cast hhi
  have hd0 : 0 ≤ ((c:ℝ)-(q:ℝ)*(k:ℝ))/(N:ℝ) :=
    div_nonneg (sub_nonneg.mpr hcq) hN.le
  have hd1 : ((c:ℝ)-(q:ℝ)*(k:ℝ))/(N:ℝ) ≤ 3/(m:ℝ) := by
    have h := div_le_div_of_nonneg_right
      (show (c:ℝ)-(q:ℝ)*(k:ℝ) ≤ (q:ℝ)+(m:ℝ)+1 by nlinarith [hcq',hkl]) hN.le
    rw [add_div,add_div] at h
    calc
      _ ≤ (q:ℝ)/(N:ℝ)+(m:ℝ)/(N:ℝ)+1/(N:ℝ) := h
      _ ≤ 1/(m:ℝ)+1/(m:ℝ)+1/(m:ℝ) := add_le_add (add_le_add hqN hmNR) hNR
      _ = 3/(m:ℝ) := by ring
  have hqpos : 0 ≤ (q:ℝ)/(N:ℝ) := by positivity
  have he0 : 0 ≤ ((q:ℝ)/(N:ℝ))*(y-(k:ℝ)) :=
    mul_nonneg hqpos (sub_nonneg.mpr hky)
  have he1 : ((q:ℝ)/(N:ℝ))*(y-(k:ℝ)) ≤ 1/(m:ℝ) := by
    calc
      _ ≤ ((q:ℝ)/(N:ℝ))*1 :=
        mul_le_mul_of_nonneg_left (by linarith) hqpos
      _ = (q:ℝ)/(N:ℝ) := mul_one _
      _ ≤ 1/(m:ℝ) := hqN
  have hrem0 : 0 ≤ ((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ) :=
    div_nonneg (sub_nonneg.mpr hMq) hN.le
  have hf0 : 0 ≤ t*(((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ)) :=
    mul_nonneg ht0 hrem0
  have hf1 : t*(((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ)) ≤ 1/(m:ℝ) := by
    calc
      _ ≤ 1*(((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ)) :=
        mul_le_mul_of_nonneg_right ht1 hrem0
      _ = ((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ) := one_mul _
      _ ≤ (m:ℝ)/(N:ℝ) := div_le_div_of_nonneg_right hrem hN.le
      _ ≤ 1/(m:ℝ) := hmNR
  have hid : (c:ℝ)/(N:ℝ)-t =
      ((c:ℝ)-(q:ℝ)*(k:ℝ))/(N:ℝ) -
      ((q:ℝ)/(N:ℝ))*(y-(k:ℝ)) -
      t*(((N:ℝ)-(m:ℝ)*(q:ℝ))/(N:ℝ)) := by
    dsimp only [y]
    field_simp [hN.ne']; ring
  change |(c:ℝ)/(N:ℝ)-t| ≤ 5/(m:ℝ)
  rw [hid]
  have hpos : 0 ≤ (1:ℝ)/(m:ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · have hlow := sub_le_sub (sub_le_sub hd0 he1) hf1
    apply le_trans _ hlow
    rw [show (5:ℝ)/(m:ℝ)=5*(1/(m:ℝ)) by ring]
    linarith only [hpos]
  · have hu := (sub_le_self _ hf0).trans ((sub_le_self _ he0).trans hd1)
    exact hu.trans (div_le_div_of_nonneg_right (by norm_num) hm.le)

/-- Actual cyclic near-midpoint rows have vanishing mesh and uniform
empirical CDF convergence. No assumption of node repetition or exact
midpoint placement is used. -/
theorem distribution_of_grid (X : Rows) (b : ℕ → ℕ)
    (hb : Tendsto b atTop atTop)
    (hsize : ∀ᶠ n : ℕ in atTop, b n ≤ n ∧ (b n+1)^2 ≤ n+1)
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (n+1),
      dist (X n i) (grid (b n) (centerIndex (b n) n i)) <
        1/((b n+1:ℕ):ℝ)) :
    rows_mesh X ∧ rows_uniform X := by
  have hden : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      5/((b n+1:ℕ):ℝ) < ε := by
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (5/ε)
    have hh : ∀ᶠ n : ℕ in atTop, J ≤ b n :=
      (tendsto_atTop.1 hb) J
    filter_upwards [hh] with n hn
    have hcast : (J:ℝ) ≤ ((b n+1:ℕ):ℝ) := by
      exact_mod_cast (show J ≤ b n+1 by omega)
    have hpos : (0:ℝ) < ((b n+1:ℕ):ℝ) := by positivity
    apply (div_lt_iff₀ hpos).2
    have h := (div_lt_iff₀ hε).1 hJ
    exact h.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hcast hε.le)
  constructor
  · intro ε hε
    filter_upwards [hsize,hclose,hden ε hε] with n hn hc hd
    intro x
    obtain ⟨i,hi⟩ := grid_near (b n) x
    let ii : Fin (n+1) := ⟨i.val,by have := i.isLt; omega⟩
    have hcenter : centerIndex (b n) n ii = i := by
      apply Fin.ext
      rw [centerIndex_val]
      exact Nat.mod_eq_of_lt i.isLt
    refine ⟨ii,?_⟩
    have hci := hc ii
    rw [hcenter] at hci
    have htt : dist (X n ii) x ≤
        dist (X n ii) (grid (b n) i) + dist (grid (b n) i) x := dist_triangle _ _ _
    rw [dist_comm (grid (b n) i) x] at htt
    have hpos : 0 ≤ (1:ℝ)/((b n+1:ℕ):ℝ) := by positivity
    have he : 5/((b n+1:ℕ):ℝ) = 5*(1/((b n+1:ℕ):ℝ)) := by ring
    rw [he] at hd
    linarith
  · intro a ha
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hh : ∀ᶠ n : ℕ in atTop,
        dist (((Finset.univ.filter (fun i : Fin (n+1) => (X n i:ℝ) ≤ a)).card:ℝ) /
        ((n+1:ℕ):ℝ)) ((a+1)/2) < ε := by
      filter_upwards [hsize,hclose,hden ε hε] with n hn hc hd
      rw [Real.dist_eq]
      exact (grid_cdf_bound X (b n) n a ha hn.2 hc).trans_lt hd
    exact eventually_atTop.1 hh

end TuranErdos1980
