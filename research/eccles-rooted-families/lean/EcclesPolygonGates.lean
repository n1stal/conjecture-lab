import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity.Basic

/-! Logarithm-free scalar replacement, exact real piecewise linear arithmetic.
Source only until separately elaborated. No reference to F's conjecture. -/
namespace EcclesDimensionFree.PolyBackup
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

def cell (S x:ℝ) : ℝ := 5/3*(x-S)+(max 0 (x-4/3*S))/2

theorem cell_bounds (S x:ℝ) (hS:0≤S) (hx:S≤x) (hx':x≤2*S) :
    0≤cell S x ∧ cell S x≤x := by
  unfold cell
  simp only [max_def]
  split <;> constructor <;> linarith

theorem inc_same (S a b:ℝ) (hb:0≤b) :
    5/3*b≤cell S (a+b)-cell S a := by
  have hh : max 0 (a-4/3*S)≤max 0 ((a+b)-4/3*S) := max_le_max_left _ (by linarith)
  unfold cell
  linarith

theorem inc_jump (S a b:ℝ) (hs:0≤S) (hlo:2*S≤a+b) (ha:a≤2*S) :
    5/3*b≤(a+b)+cell (2*S) (a+b)-cell S a := by
  unfold cell
  simp only [max_def]
  repeat' split
  all_goals linarith

theorem split_0_0 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:1*S≤a) (ha':a≤2*S) (hm:1*S≤a+b) (hm':a+b≤2*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 0*(a+b)+cell (1*S) (a+b)-
      (0*a+cell (1*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem split_0_1 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:1*S≤a) (ha':a≤2*S) (hm:2*S≤a+b) (hm':a+b≤4*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 1*(a+b)+cell (2*S) (a+b)-
      (0*a+cell (1*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem split_1_1 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:2*S≤a) (ha':a≤4*S) (hm:2*S≤a+b) (hm':a+b≤4*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 1*(a+b)+cell (2*S) (a+b)-
      (1*a+cell (2*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem split_1_2 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:2*S≤a) (ha':a≤4*S) (hm:4*S≤a+b) (hm':a+b≤8*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 2*(a+b)+cell (4*S) (a+b)-
      (1*a+cell (2*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem split_2_2 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:4*S≤a) (ha':a≤8*S) (hm:4*S≤a+b) (hm':a+b≤8*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 2*(a+b)+cell (4*S) (a+b)-
      (2*a+cell (4*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem split_2_3 (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S)
    (ha:4*S≤a) (ha':a≤8*S) (hm:8*S≤a+b) (hm':a+b≤16*S) (hba:b≤a) :
    min b (5/8*(a-b)) ≤ 3*(a+b)+cell (8*S) (a+b)-
      (2*a+cell (4*S) a)-cell S b-2*b := by
  unfold cell
  simp only [max_def,min_def]
  repeat' split
  all_goals linarith

theorem top_0 (S x:ℝ) (hS:0≤S) (hx:S≤x) (hx':x≤2*S) (ht:x≤1*S) :
    0*x+cell (1*S) (1*S+x)-cell S x-2*x≤5/12*(1*S) := by
  unfold cell
  simp only [max_def]
  repeat' split
  all_goals linarith

theorem top_1 (S x:ℝ) (hS:0≤S) (hx:S≤x) (hx':x≤2*S) (ht:x≤2*S) :
    1*x+cell (2*S) (2*S+x)-cell S x-2*x≤5/12*(2*S) := by
  unfold cell
  simp only [max_def]
  repeat' split
  all_goals linarith

theorem top_2 (S x:ℝ) (hS:0≤S) (hx:S≤x) (hx':x≤2*S) (ht:x≤4*S) :
    2*x+cell (4*S) (4*S+x)-cell S x-2*x≤5/12*(4*S) := by
  unfold cell
  simp only [max_def]
  repeat' split
  all_goals linarith

theorem top_3 (S x:ℝ) (hS:0≤S) (hx:S≤x) (hx':x≤2*S) (ht:x≤8*S) :
    3*x+cell (8*S) (8*S+x)-cell S x-2*x≤5/12*(8*S) := by
  unfold cell
  simp only [max_def]
  repeat' split
  all_goals linarith

theorem pow_large (d : ℕ) (hd:4≤d) :
    2*(d:ℝ)-7/3 ≤ 5/12*(2:ℝ)^d := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hd
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [show 4+(n+1)=(4+n)+1 by omega, pow_succ]
    push_cast at ih ⊢
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    have I:=ih (by omega)
    linarith only [hn,I]

theorem top_large (d:ℕ) (S x:ℝ) (hS:0≤S) (hs:S≤x) (hx:x≤2*S) (hd:4≤d) :
    (d:ℝ)*x+cell ((2:ℝ)^d*S) ((2:ℝ)^d*S+x)-cell S x-2*x ≤
      5/12*((2:ℝ)^d*S) := by
  have hp : (16:ℝ)≤2^d := by
    have hh:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
    norm_num at hh
    exact hh
  have hp' := mul_le_mul_of_nonneg_right hp hS
  have hr : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
  have hpos : 0≤(d:ℝ)-2 := sub_nonneg.mpr hr
  have hprice:=mul_le_mul_of_nonneg_left hx hpos
  have hh:=mul_le_mul_of_nonneg_right (pow_large d hd) hS
  have hl : 0≤max 0 (x-4/3*S) := le_max_left _ _
  have hz : (2:ℝ)^d*S+x-4/3*(2^d*S)≤0 := by linarith
  unfold cell
  rw [max_eq_left hz]
  nlinarith only [hprice,hh,hl]

end
end EcclesDimensionFree.PolyBackup
