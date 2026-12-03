import EcclesCombinatorialDefinitions
import Mathlib.Basic.Real.Basic

namespace EcclesDimensionFree
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
def delta (B : Family α) : ℝ :=
  (colexWeight B.card : ℝ) + B.card - weight B
end
end EcclesDimensionFree
