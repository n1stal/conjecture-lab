module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace SZ
open Set Filter
open scoped BigOperators Topology

def tp (m : ℕ) (x : ℝ) : ℝ := (max x 0)^m

theorem tp_cont (m : ℕ) : Continuous (tp m) :=
  (continuous_id.max continuous_const).pow m

theorem tp_zero_of_nonpos {m : ℕ} (hm : 0<m) {x : ℝ} (hx : x≤0) : tp m x=0 := by
  simp [tp,max_eq_right hx,zero_pow (by omega : m≠0)]

theorem tp_deriv {m : ℕ} (hm : 2≤m) (x : ℝ) :
    HasDerivAt (tp m) ((m:ℝ)*tp (m-1) x) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [tp_zero_of_nonpos (by omega) hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact tp_zero_of_nonpos (by omega) hy.le
  · rw [tp_zero_of_nonpos (by omega) (le_refl _),mul_zero]
    have hl : HasDerivWithinAt (tp m) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
      · intro y hy
        exact tp_zero_of_nonpos (by omega) hy
      · exact le_refl _
    have hr : HasDerivWithinAt (tp m) 0 (Ici 0) 0 := by
      have h := hasDerivAt_pow m (0:ℝ)
      rw [zero_pow (by omega : m-1≠0),mul_zero] at h
      apply h.hasDerivWithinAt.congr_of_mem
      · intro y hy
        simp [tp,max_eq_left hy]
      · exact le_refl _
    have hu := hl.union hr
    rw [Iic_union_Ici] at hu
    exact hu.hasDerivAt univ_mem
  · rw [tp,max_eq_left hx.le]
    apply (hasDerivAt_pow m x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact congrArg (fun z:ℝ=>z^m) (max_eq_left hy.le)

def binSum (n : ℕ) (f : ℕ→ℝ) : ℝ :=
    ∑ j∈Finset.range (n+1), (-1:ℝ)^j * (n.choose j:ℝ) * f j

theorem binSum_succ (n : ℕ) (f : ℕ→ℝ) :
    binSum (n+1) f = binSum n f - binSum n (fun j=>f (j+1)) := by
  unfold binSum
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => lhs; rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero,one_mul]
  have he : ∑ j∈Finset.range n, (-1:ℝ)^(j+1)*(n.choose (j+1):ℝ)*f (j+1) =
      ∑ j∈Finset.range (n+1), (-1:ℝ)^(j+1)*(n.choose (j+1):ℝ)*f (j+1) := by
    rw [Finset.sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
    simp
  rw [he]
  have h : (∑ j∈Finset.range (n+1), (-1:ℝ)^(j+1)*((n+1).choose (j+1):ℝ)*f (j+1)) =
      (∑ j∈Finset.range (n+1), (-1:ℝ)^(j+1)*(n.choose (j+1):ℝ)*f (j+1)) -
      (∑ j∈Finset.range (n+1), (-1:ℝ)^j*(n.choose j:ℝ)*f (j+1)) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring
  rw [h]
  ring

def density (n : ℕ) (x : ℝ) : ℝ :=
    binSum n (fun j=>tp (n-1) (x-(j:ℝ)))

def spline (k : ℕ) (x : ℝ) : ℝ :=
    ∑ j∈Finset.range (k+1), (-1:ℝ)^j * (k.choose j:ℝ) * (max (x-(j:ℝ)) 0)^(k-2)

theorem density_cont (n : ℕ) : Continuous (density n) := by
  unfold density binSum
  exact continuous_finsetSum _ (fun j hj=> continuous_const.mul ((tp_cont _).comp (continuous_id.sub continuous_const)))

theorem spline_eq_diff {k : ℕ} (hk : 2≤k) (x : ℝ) :
    spline k x = density (k-1) x - density (k-1) (x-1) := by
  change binSum k (fun j=>tp (k-2) (x-(j:ℝ))) = _
  have he : k=(k-1)+1 := by omega
  have ht : k-2=(k-1)-1 := by omega
  conv_lhs => rw [show k=(k-1)+1 by omega,binSum_succ]
  unfold density
  have hsub : ∀ j:ℕ, x-((j+1:ℕ):ℝ)=x-1-(j:ℝ) := by intro j; push_cast; ring
  congr 2; funext j; simp; congr 1; ring

theorem density_deriv {n : ℕ} (hn : 3≤n) (x : ℝ) :
    HasDerivAt (density n) (((n-1:ℕ):ℝ)*(density (n-1) x-density (n-1) (x-1))) x := by
  have hh (j : ℕ) :
      HasDerivAt (fun y => (-1:ℝ)^j * (n.choose j:ℝ) * tp (n-1) (y-(j:ℝ)))
        ((-1:ℝ)^j * (n.choose j:ℝ) * (((n-1:ℕ):ℝ)*tp (n-2) (x-(j:ℝ)))) x := by
    have h := HasDerivAt.comp x (tp_deriv (by omega : 2≤n-1) (x-(j:ℝ))) ((hasDerivAt_id x).sub_const (j:ℝ))
    have he : n-1-1=n-2 := by omega
    simpa [Function.comp_def,he] using HasDerivAt.const_mul ((-1:ℝ)^j * (n.choose j:ℝ)) h
  have H := HasDerivAt.fun_sum (u:=Finset.range (n+1)) (fun j hj=>hh j)
  have he : (∑ j∈Finset.range (n+1), (-1:ℝ)^j * (n.choose j:ℝ) *
      (((n-1:ℕ):ℝ)*tp (n-2) (x-(j:ℝ)))) = ((n-1:ℕ):ℝ)*spline n x := by
    rw [spline,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold tp
    ring
  rw [he,spline_eq_diff (by omega)] at H
  exact H

theorem density_zero {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : x≤0) : density n x=0 := by
  unfold density binSum
  apply Finset.sum_eq_zero
  intro j hj
  have he : x-(j:ℝ)≤0 := by exact sub_nonpos.mpr (hx.trans (Nat.cast_nonneg _))
  change (-1:ℝ)^j * (n.choose j:ℝ) * tp (n-1) (x-(j:ℝ))=0
  rw [tp_zero_of_nonpos (by omega) he,mul_zero]

end SZ
