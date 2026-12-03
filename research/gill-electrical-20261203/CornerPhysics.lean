module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace GillBell

open scoped BigOperators
noncomputable section

abbrev Bit := Fin 2

def bitSign (b : Bit) : ℝ := if b=0 then 1 else -1
/-- Rows are unnormalized orthogonal real measurement vectors. -/
def rot (r : ℝ) (o i : Bit) : ℝ :=
  if o=0 then if i=0 then 1 else r else if i=0 then -r else 1
/-- Born probabilities for the normalized bipartite vector proportional to
`|00> + ε |11>`, with the two normalized real projective bases `rot r`, `rot s`.
The denominator is exactly the product of all three squared normalization factors. -/
def prob (ε r s : ℝ) (a b : Bit) : ℝ :=
  (rot r a 0 * rot s b 0 + ε * rot r a 1 * rot s b 1)^2 /
    ((1+ε^2)*(1+r^2)*(1+s^2))

def cosParam (r : ℝ) : ℝ := (1-r^2)/(1+r^2)
def sinParam (r : ℝ) : ℝ := 2*r/(1+r^2)
def stateZ (ε : ℝ) : ℝ := (1-ε^2)/(1+ε^2)
def stateX (ε : ℝ) : ℝ := 2*ε/(1+ε^2)

theorem rot_orthogonal (r : ℝ) (a b : Bit) :
    ∑ i : Bit, rot r a i * rot r b i = if a=b then 1+r^2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [rot, Fin.sum_univ_two] <;> ring

theorem prob_nonneg (ε r s : ℝ) (a b : Bit) : 0 ≤ prob ε r s a b := by
  unfold prob
  exact div_nonneg (sq_nonneg _) (by positivity)

theorem prob_unit (ε r s : ℝ) : ∑ a : Bit, ∑ b : Bit, prob ε r s a b = 1 := by
  simp [Fin.sum_univ_two,prob,rot]
  have hε : 1+ε^2 ≠ 0 := by positivity
  have hr : 1+r^2 ≠ 0 := by positivity
  have hs : 1+s^2 ≠ 0 := by positivity
  field_simp [hε,hr,hs]
  ring

theorem prob_A (ε r s : ℝ) :
    ∑ a : Bit, ∑ b : Bit, bitSign a * prob ε r s a b = stateZ ε * cosParam r := by
  simp [Fin.sum_univ_two,bitSign,prob,rot,stateZ,cosParam]
  have hε : 1+ε^2 ≠ 0 := by positivity
  have hr : 1+r^2 ≠ 0 := by positivity
  have hs : 1+s^2 ≠ 0 := by positivity
  field_simp [hε,hr,hs]
  ring

theorem prob_B (ε r s : ℝ) :
    ∑ a : Bit, ∑ b : Bit, bitSign b * prob ε r s a b = stateZ ε * cosParam s := by
  simp [Fin.sum_univ_two,bitSign,prob,rot,stateZ,cosParam]
  have hε : 1+ε^2 ≠ 0 := by positivity
  have hr : 1+r^2 ≠ 0 := by positivity
  have hs : 1+s^2 ≠ 0 := by positivity
  field_simp [hε,hr,hs]
  ring

theorem prob_AB (ε r s : ℝ) :
    ∑ a : Bit, ∑ b : Bit, bitSign a * bitSign b * prob ε r s a b =
      cosParam r * cosParam s + stateX ε * sinParam r * sinParam s := by
  simp [Fin.sum_univ_two,bitSign,prob,rot,stateX,cosParam,sinParam]
  have hε : 1+ε^2 ≠ 0 := by positivity
  have hr : 1+r^2 ≠ 0 := by positivity
  have hs : 1+s^2 ≠ 0 := by positivity
  field_simp [hε,hr,hs]
  ring

end
end GillBell
