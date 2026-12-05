module
public import FitBinaryTree
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators ENNReal Classical

abbrev MarkRule := ℕ → ℕ → ℕ → Prop
def lag (D j : ℕ) := j + delay D j
def localBad (D : ℕ) (B : MarkRule) (j a v : ℕ) : Finset ℕ := by
  classical exact (range (2^(a+lag D j))).filter fun i => i/2^(lag D j)=v ∧ B j (a+j) i
def marked (D J : ℕ) (B : MarkRule) (v : CellIndex) : Prop :=
  ∃ a j, J≤j ∧ v.1=a+lag D j ∧ B j (a+j) v.2
def survivors (D J : ℕ) (B : MarkRule) := noHit (marked D J B)

theorem survivor_clear {D J : ℕ} {B : MarkRule} {x : Code} (h : x∈survivors D J B)
    {j k : ℕ} (hj : J≤j) (hk : j≤k) :
    ¬B j k (bitIndex x (k+delay D j)) := by
  intro hm
  apply h (k+delay D j)
  exact ⟨k-j,j,hj,by dsimp [lag]; omega,by simpa [Nat.sub_add_cancel hk] using hm⟩

def epsMark (C : ℝ) (j : ℕ) : ℝ := C*((2:ℝ)^j)⁻¹*((lam j)⁻¹)^4
def markCoeff (C q : ℝ) (D j : ℕ) : ℝ := epsMark C j*(2*q)^(lag D j)

/-- Uniform geometric majorant independent of the depth of the ancestor. -/
theorem markCoeff_bound {C q : ℝ} (hC : 0≤C) (hlo : (1:ℝ)/2<q) (hhi : q≤3/5)
    (D j : ℕ) :
    markCoeff C q D j ≤ C*(2*q)^D*((24:ℝ)/25)^j := by
  have hq : 0≤q := by linarith
  have hstep : 1≤2*q := by linarith
  have hmax : 2*q≤6/5 := by linarith
  have hj : 32*(j/32)≤j := by omega
  have hp : (16:ℝ)^(j/32) ≤ (4/3:ℝ)^j := calc
    (16:ℝ)^(j/32) ≤ ((4/3:ℝ)^32)^(j/32) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (4/3:ℝ)^(32*(j/32)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj
  have hfac : (2*q)^(j+j/32) ≤ ((6/5:ℝ)^2)^j := calc
    _ ≤ (6/5:ℝ)^(j+j/32) := pow_le_pow_left₀ (by positivity) hmax _
    _ ≤ (6/5:ℝ)^(2*j) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := pow_mul _ _ _
  have hx : ((lam j)⁻¹)^4 = (16:ℝ)^(j/32) := by
    simp only [lam,one_div,inv_inv]
    rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hf := mul_le_mul hp hfac (by positivity) (by positivity)
  have hh : markCoeff C q D j =
      (C*(2*q)^D*((2:ℝ)^j)⁻¹) * ((16:ℝ)^(j/32)*(2*q)^(j+j/32)) := by
    unfold markCoeff epsMark lag delay
    rw [hx,show j+(D+j/32)=D+(j+j/32) by omega,pow_add]; ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  rw [←inv_pow, ←mul_pow]
  calc
    _ = C*(2*q)^D * (((2:ℝ)⁻¹)^j * ((4/3:ℝ)*((6/5:ℝ)^2))^j) := by ring
    _ = _ := by rw [←mul_pow]; norm_num

/-- A common cutoff after which the total charged cost is below the positive
gain per surviving parent. All bounds are finite and uniform over the horizon. -/
theorem choose_mark_tail {C q : ℝ} (hC : 0≤C) (hq : (1:ℝ)/2<q)
    (hmax : q≤3/5) (D : ℕ) :
    ∃J : ℕ, 1≤J ∧ ∀H,
      (∑j∈(range (H+1)).filter (fun j => J≤j),markCoeff C q D j)≤2*q-1 := by
  let r : ℝ := 24/25
  have hr : 0<r := by norm_num [r]
  have hr' : r<1 := by norm_num [r]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have hu : Filter.Tendsto (fun n : ℕ => (C*(2*q)^D/(1-r))*r^n)
      Filter.atTop (nhds 0) := by simpa using ht.const_mul (C*(2*q)^D/(1-r))
  obtain ⟨u,hu'⟩ := Filter.eventually_atTop.1
    (hu.eventually_lt_const (show 0<2*q-1 by linarith))
  refine ⟨u+1,by omega,fun H => ?_⟩
  let J := u+1
  let S := (range (H+1)).filter (fun j => J≤j)
  have hsubset : S ⊆ Ico J (J+H+1) := by
    intro j h; simp [S] at h; simp; omega
  have htail : (∑j∈Ico J (J+H+1),r^j)≤r^J/(1-r) := by
    exact geom_sum_Ico_le_of_lt_one hr.le hr'
  calc
    (∑j∈S,markCoeff C q D j) ≤ ∑j∈S,(C*(2*q)^D)*r^j :=
      sum_le_sum fun j _ => markCoeff_bound hC hq hmax D j
    _ ≤ ∑j∈Ico J (J+H+1),(C*(2*q)^D)*r^j :=
      sum_le_sum_of_subset_of_nonneg hsubset (by intros; positivity)
    _ ≤ (C*(2*q)^D)* (r^J/(1-r)) := by
      rw [←mul_sum]; exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (C*(2*q)^D/(1-r))*r^J := by ring
    _ ≤ 2*q-1 := (hu' J (by dsimp [J]; omega)).le

end Erdos1991Cesaro.FixedCheb

