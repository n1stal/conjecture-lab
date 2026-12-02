module
public import SZSplineShape
public import Mathlib.Analysis.Calculus.DSlope
@[expose] public section
namespace SZ
open Set
open scoped BigOperators Topology

theorem spline_cont {k : ℕ} (hk : 2≤k) : Continuous (spline k) := by
  have he : spline k = fun x => density (k-1) x-density (k-1) (x-1) := funext (spline_eq_diff hk)
  rw [he]
  exact (density_cont _).sub ((density_cont _).comp (continuous_id.sub continuous_const))

theorem spline_pos {k : ℕ} (hk : 3≤k) {x : ℝ} (hx : 0<x) (hxc : x<(k:ℝ)/2) :
    0<spline k x := by
  rw [spline_eq_diff (by omega)]
  apply density_diff_pos (by omega : 2≤k-1) (density_shape _ (by omega)) hx
  have he : ((k-1:ℕ):ℝ)+1=k := by push_cast [Nat.cast_sub (by omega : 1≤k)]; ring
  rwa [he]

theorem spline_center_zero {k : ℕ} (hk : 3≤k) :
    spline k ((k:ℝ)/2)=0 := by
  rw [spline_eq_diff (by omega)]
  have h := (density_shape (k-1) (by omega)).1 ((k:ℝ)/2)
  have he : ((k-1:ℕ):ℝ)-(k:ℝ)/2=(k:ℝ)/2-1 := by
    rw [Nat.cast_sub (by omega : 1≤k)]
    push_cast
    ring
  rw [he] at h
  rw [h,sub_self]

theorem spline_deriv {k : ℕ} (hk : 4≤k) (x : ℝ) :
    HasDerivAt (spline k)
      (((k-2:ℕ):ℝ)*(density (k-2) x-density (k-2) (x-1)) -
        ((k-2:ℕ):ℝ)*(density (k-2) (x-1)-density (k-2) (x-2))) x := by
  have h1 := density_deriv (by omega : 3≤k-1) x
  have h2 := density_deriv (by omega : 3≤k-1) (x-1)
  have h3 := HasDerivAt.comp x h2 ((hasDerivAt_id x).sub_const (1:ℝ))
  have h4 := h1.sub h3
  have he : spline k = fun x=>density (k-1) x-density (k-1) (x-1) := funext (spline_eq_diff (by omega))
  rw [he]
  have ht : k-1-1=k-2 := by omega
  convert h4 using 1
  · rfl
  · simp [ht,show x-1-1=x-2 by ring]

theorem spline_deriv_center_neg {k : ℕ} (hk : 5≤k) :
    deriv (spline k) ((k:ℝ)/2)<0 := by
  rw [(spline_deriv (by omega) ((k:ℝ)/2)).deriv]
  have hs := (density_shape (k-2) (by omega)).1 ((k:ℝ)/2)
  have he : ((k-2:ℕ):ℝ)-(k:ℝ)/2=(k:ℝ)/2-2 := by
    rw [Nat.cast_sub (by omega : 2≤k)]
    push_cast
    ring
  rw [he] at hs
  have hd : 0 < density (k-2) ((k:ℝ)/2-1) - density (k-2) ((k:ℝ)/2-2) := by
    have hx : 0<(k:ℝ)/2-1 := by
      have hk' : (5:ℝ)≤k := by exact_mod_cast hk
      linarith
    have hxc : (k:ℝ)/2-1<(((k-2:ℕ):ℝ)+1)/2 := by
      rw [Nat.cast_sub (by omega : 2≤k)]
      push_cast
      linarith
    have h := density_diff_pos (by omega : 2≤k-2) (density_shape _ (by omega)) hx hxc
    convert h using 2; ring
  rw [←hs]
  have hpos : 0<((k-2:ℕ):ℝ) := by exact_mod_cast (by omega : 0<k-2)
  nlinarith [mul_pos hpos hd]

theorem spline_lower {k : ℕ} (hk : 5≤k) :
    ∃ c:ℝ, 0<c ∧ ∀ x:ℝ, 1/2≤x → x≤(k:ℝ)/2 → c*((k:ℝ)/2-x)≤spline k x := by
  let a : ℝ := (k:ℝ)/2
  let g := fun x=> -dslope (spline k) a x
  have hg : Continuous g := by
    apply Continuous.neg
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x=a
    · subst x
      exact continuousAt_dslope_same.mpr (spline_deriv (by omega) a).differentiableAt
    · exact (continuousAt_dslope_of_ne h).mpr (spline_cont (by omega)).continuousAt
  have ha : (1/2:ℝ)≤a := by
    have hk' : (5:ℝ)≤k := by exact_mod_cast hk
    dsimp [a]
    linarith
  have hzero : spline k a=0 := spline_center_zero (by omega)
  have heq (x : ℝ) : (a-x)*g x=spline k x := by
    have h := sub_smul_dslope (spline k) a x
    rw [hzero,sub_zero,smul_eq_mul] at h
    dsimp [g]
    nlinarith
  have hp (x : ℝ) (hx : x ∈ Icc (1/2) a) : 0<g x := by
    by_cases h : x=a
    · subst x
      dsimp [g]
      rw [dslope_same]
      have h := spline_deriv_center_neg hk
      exact neg_pos.mpr h
    · have hlt : x<a := lt_of_le_of_ne hx.2 h
      have hsp : 0<spline k x := spline_pos (by omega) (by have := hx.1; linarith) hlt
      have he := heq x
      by_contra hn
      have hn' : g x≤0 := le_of_not_gt hn
      have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) hn'
      linarith
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha,le_refl _⟩ hg.continuousOn
  refine ⟨g z,hp z hz,?_⟩
  intro x hx hxa
  have hxm : x∈Icc (1/2:ℝ) a := ⟨hx,hxa⟩
  have hle : g z≤g x := hmin hxm
  have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hxa)
  rw [mul_comm (g x),heq] at hmul
  exact hmul

end SZ
