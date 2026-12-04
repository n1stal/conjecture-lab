module
public import NegativeCircuitWalsh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
namespace E27
lemma diffN_fifth_abs : diffN 7 (fun x:ℝ => |x|^5) 6 = -2 := by
  norm_num [diffN]
lemma diffN_fifth_rpow : diffN 7 (fun x:ℝ => |x|^(5:ℝ)) 6 = -2 := by
  have h : (5:ℝ) = ((5:ℕ):ℝ) := by norm_num
  rw [h]
  simpa only [Real.rpow_natCast] using diffN_fifth_abs
#print axioms diffN_fifth_abs
#print axioms diffN_fifth_rpow
end E27
end
