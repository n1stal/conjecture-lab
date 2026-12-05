module
public import PowerSumInteriorUpper
public import PowerSumAsymptoticBase
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Filter Finset Real
open scoped Topology BigOperators Classical

/-- The literal strict interior problem has sharp logarithmic leading
coefficient at most one half, for every sufficiently large degree. -/
theorem sharp_interior_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∃z : Fin n→ℂ, Inside z ∧
      powerTotal z≤(1/2+ε)*Real.log (n:ℝ) := by
  let δ:=min (ε/4) (1/8)
  let lam:=1/2+δ
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ8 : δ≤1/8 := min_le_right _ _
  have hδε : δ≤ε/4 := min_le_left _ _
  have hlam0 : 0<lam := by dsimp [lam]; linarith
  have hlam1 : lam≤1 := by dsimp [lam]; linarith
  obtain ⟨D,hD⟩:=exists_nat_gt (max (2:ℝ) (4*lam/δ))
  have hDreal : (2:ℝ)<(D:ℝ) := (le_max_left _ _).trans_lt hD
  have hD2 : 2≤D := by exact_mod_cast hDreal.le
  have hD0 : 0<D := by omega
  have hDpos : (0:ℝ)<(D:ℝ) := by exact_mod_cast hD0
  let η := 1/(D:ℝ)
  have hη0 : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1/2 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) hDreal.le
  have hηlam : lam*η<δ/4 := by
    have hd := (le_max_right _ _).trans_lt hD
    have he : 4*lam<(D:ℝ)*δ := (div_lt_iff₀ hδ).mp hd
    dsimp [η]
    rw [mul_one_div]
    apply (div_lt_iff₀ hDpos).mpr
    nlinarith
  have hcoef : 1+δ≤(2-η)*(1-η)*lam := by
    dsimp [lam] at *
    nlinarith [mul_nonneg (sq_nonneg η) (show 0≤1/2+δ by linarith)]
  let τ:=min δ η
  have hτ : 0<τ := lt_min hδ hη0
  have hlogsmall : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)≤τ*(n:ℝ) := by
    filter_upwards [eventually_log_le_rpow_mul (δ:=1) (C:=τ) (by norm_num) hτ] with n hn
    simpa only [Real.rpow_one] using hn
  filter_upwards [hlogsmall,eventually_log_le_rpow_mul (δ:=δ) (C:=δ/12) hδ (by positivity),
    eventually_log_ge (max 1 (2*(D:ℝ)/lam)),eventually_ge_atTop (2*D)] with n hsmall hsmall2 hLbig hnD
  let L:=Real.log (n:ℝ)
  let M:=lam*L
  let q:=M/(n:ℝ)
  let r:=n-n/D
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL1 : 1≤L := (le_max_left _ _).trans hLbig
  have hL0 : 0<L := by linarith
  have hM0 : 0<M := mul_pos hlam0 hL0
  have hMD : 2*(D:ℝ)≤M := by
    have h := (le_max_right _ _).trans hLbig
    have hh := (div_le_iff₀ hlam0).mp h
    dsimp [M]
    nlinarith
  have hM1 : 1≤M := by linarith
  have hML : M≤L := by dsimp [M]; nlinarith
  have hq0 : 0<q := div_pos hM0 hn0
  have hqτ : q≤τ := (div_le_iff₀ hn0).mpr (hML.trans hsmall)
  have hqδ : q≤δ := hqτ.trans (min_le_left _ _)
  have hqη : q≤η := hqτ.trans (min_le_right _ _)
  have hq1 : q<1 := by linarith
  have hnq : (n:ℝ)*q=M := by dsimp [q]; field_simp [hn0.ne']
  have h4M : 4*M<(n:ℝ) := by
    have hq8 : q≤1/8 := hqδ.trans hδ8
    have hh:=mul_le_mul_of_nonneg_left hq8 hn0.le
    rw [hnq] at hh
    linarith
  have hdiv0 : 0<n/D := Nat.div_pos (by omega) hD0
  have hdivle : n/D≤n := Nat.div_le_self _ _
  have hrn : r<n := by dsimp [r]; omega
  have hrcast : (r:ℝ)=(n:ℝ)-(n/D:ℕ) := by dsimp [r]; exact Nat.cast_sub hdivle
  have hdivReal : ((n/D:ℕ):ℝ)≤(n:ℝ)/(D:ℝ) := Nat.cast_div_le
  have hrLow : (1-η)*(n:ℝ)≤(r:ℝ) := by
    rw [hrcast]
    dsimp [η]
    have he : (1/(D:ℝ))*(n:ℝ)=(n:ℝ)/(D:ℝ) := by ring
    nlinarith
  have hrq : (r:ℝ)*q≤M := by
    rw [←hnq]
    apply mul_le_mul_of_nonneg_right _ hq0.le
    exact_mod_cast hrn.le
  have hdivEq : (D:ℝ)*((n/D:ℕ):ℝ)+((n%D:ℕ):ℝ)=(n:ℝ) := by
    exact_mod_cast Nat.div_add_mod n D
  have hmod : ((n%D:ℕ):ℝ)<(D:ℝ) := by exact_mod_cast Nat.mod_lt n hD0
  have hnDr : 2*(D:ℝ)≤(n:ℝ) := by exact_mod_cast hnD
  have hdivLow : (n:ℝ)≤2*(D:ℝ)*((n/D:ℕ):ℝ) := by nlinarith
  have htail : 1≤((n-r:ℕ):ℝ)*q := by
    have hnr : n-r=n/D := by dsimp [r]; omega
    rw [hnr]
    have hmul := mul_le_mul_of_nonneg_right hdivLow hq0.le
    rw [hnq] at hmul
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_left hbad (show 0<2*(D:ℝ) by positivity)
    nlinarith
  obtain ⟨z,hz,hbound⟩:=interior_finite_upper hrn hq0 hq1 hM1 hrq htail h4M
  refine ⟨z,hz,?_⟩
  let B:=(1+q)/(1-q)
  have hB0 : 0<B := div_pos (by linarith) (sub_pos.mpr hq1)
  have hBLog : (2-q)*q≤Real.log B := ratio_log_lower hq0 hq1
  have hLog : (1+δ)*L≤(r:ℝ)*Real.log B := by
    have hsq : (2-η)*q≤(2-q)*q :=
      mul_le_mul_of_nonneg_right (by linarith) hq0.le
    have hpos : 0≤(2-η)*q := mul_nonneg (by linarith) hq0.le
    calc
      _ ≤ ((2-η)*(1-η)*lam)*L := mul_le_mul_of_nonneg_right hcoef hL0.le
      _ = ((1-η)*(n:ℝ))*((2-η)*q) := by
        calc
          _ = (2-η)*(1-η)*M := by dsimp [M]; ring
          _ = _ := by rw [←hnq]; ring
      _ ≤ (r:ℝ)*((2-η)*q) := mul_le_mul_of_nonneg_right hrLow hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsq.trans hBLog) (by positivity)
  have hPow : (n:ℝ)^(1+δ)≤B^r := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) (pow_pos hB0 _)).mp
    rw [Real.log_rpow hn0,Real.log_pow]
    exact hLog
  have hmain : (n:ℝ)*q/(1-q)≤(1/2+2*δ)*L := by
    rw [hnq]
    apply (div_le_iff₀ (sub_pos.mpr hq1)).mpr
    have hscalar : lam≤(1/2+2*δ)*(1-δ) := by
      dsimp [lam]
      nlinarith [mul_nonneg hδ.le (show 0≤1/4-δ by linarith)]
    have hh := mul_le_mul_of_nonneg_right hscalar hL0.le
    have hq := mul_le_mul_of_nonneg_left (show 1-δ≤1-q by linarith)
        (mul_nonneg (show 0≤1/2+2*δ by linarith) hL0.le)
    dsimp [M]
    nlinarith
  have hK : (4*M+2)*(M+1)≤12*L^2 := by
    have h1 : 4*M+2≤6*L := by linarith
    have h2 : M+1≤2*L := by linarith
    have hh := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hcorr : (n:ℝ)*(4*M+2)*(M+1)/B^r≤δ*L := by
    have hp : 0<(n:ℝ)^δ := Real.rpow_pos_of_pos hn0 _
    calc
      _ ≤ (n:ℝ)*(4*M+2)*(M+1)/(n:ℝ)^(1+δ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn0 _) hPow
      _ = ((4*M+2)*(M+1))/(n:ℝ)^δ := by
        rw [Real.rpow_add hn0,Real.rpow_one]
        field_simp [hn0.ne',hp.ne'] <;> ring
      _ ≤ 12*L^2/(n:ℝ)^δ := div_le_div_of_nonneg_right hK hp.le
      _ ≤ _ := by
        apply (div_le_iff₀ hp).mpr
        have hh := mul_le_mul_of_nonneg_right hsmall2 hL0.le
        nlinarith
  change powerTotal z≤(1/2+ε)*L
  apply hbound.trans
  change (n:ℝ)*q/(1-q)+(n:ℝ)*(4*M+2)*(M+1)/B^r≤_
  nlinarith [mul_nonneg (show 0≤ε-3*δ by linarith) hL0.le]

#print axioms sharp_interior_upper

end Erdos1983PowerSum
