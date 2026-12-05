module
public import FitHausdorffPaths
public import FitBinaryTree

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set
open scoped ENNReal NNReal BigOperators

def codeAngle (a b : ℝ) (p : Code) : ℝ :=
  a+(b-a)*normalizedPoint (bitIndex p)

theorem index_steps (p : Code) (d : ℕ) :
    2*bitIndex p d ≤ bitIndex p (d+1) ∧ bitIndex p (d+1) ≤ 2*bitIndex p d+1 := by
  rw [bitIndex]
  cases p d <;> simp <;> omega

theorem codeAngle_mem_cell (a b : ℝ) (hab : a<b) (p : Code) (d : ℕ) :
    codeAngle a b p ∈ cell a b d (bitIndex p d) :=
  affinePoint_mem_cell (bitIndex p) (index_steps p) hab d

theorem codeAngle_mem (a b : ℝ) (hab : a<b) (p : Code) :
    codeAngle a b p ∈ Icc a b := by
  simpa [cell,bitIndex] using codeAngle_mem_cell a b hab p 0

/-- All losses are encoded in a single nonnegative binary cylinder weight q.
A smaller q supplies the stronger cutset lower bound. -/
theorem angular_dim_of_cylinderFloor {P : Set Code} {q : ℝ} (a b : ℝ) (hab : a<b)
    (s : ℝ≥0) (hs : 0<s) (hs1 : s≤1)
    (hq0 : 0≤q) (hq : q ≤ ((1:ℝ)/2)^(s:ℝ)) (hfloor : CylinderFloor P q) :
    (s:ℝ≥0∞) ≤ dimH (codeAngle a b '' P) := by
  apply angular_dim_of_indexed_cylinderFloor P bitIndex a b hab s hs hs1 (fun p _ => index_steps p)
  intro D W hcov
  have hh := cylinderFloor_indexed hfloor (fun i : ℕ × Fin 5 => (D i, W i)) hcov
  refine hh.trans (ENNReal.tsum_le_tsum (fun i => ?_))
  change ENNReal.ofReal (q^(D i)) ≤ dyWeight s (D i)
  rw [dyWeight,dyWidth, ENNReal.ofReal_rpow_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast_mul (by norm_num : 0≤(1:ℝ)/2), mul_comm (D i:ℝ),
    Real.rpow_mul_natCast (by norm_num : 0≤(1:ℝ)/2)]
  exact pow_le_pow_left₀ hq0 hq _

end Erdos1991Cesaro.FixedCheb
