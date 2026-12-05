module
public import TailFinalLower
public import TailChebUpper
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Polynomial Erdos1991Cesaro
open scoped Classical ENNReal Topology Polynomial

/-- Erdős, Mathematica (Cluj) 10 (1968), pp. 67--68: the sharp order of
the greatest eventual all-node-row superlevel measure, including the
square-root prefactor. The functional E is the actual real-Lebesgue
measure extremum of single degree<n polynomials, not a pointwise row
Lebesgue-function or angular proxy. The proof gives two-sided order,
not a claim about the exact multiplicative limit constant. -/
theorem erdos1968_p68_sharp_order :
    ∃ c C A₀:ℝ,0<c ∧ 0<C ∧ 0<A₀ ∧ ∀ A≥A₀,
      c/Real.sqrt A*Real.exp (-(Real.pi/2)*A)≤E A ∧
      E A≤C/Real.sqrt A*Real.exp (-(Real.pi/2)*A) := by
  obtain ⟨c,a,hc,ha,hl⟩:=E_sharp_lower
  obtain ⟨C,b,hC,hb,hu⟩:=rowTail_cheb_upper
  refine ⟨c,C,max a b,hc,hC,ha.trans_le (le_max_left _ _),?_⟩
  intro A hA
  have haA:a≤A:=(le_max_left _ _).trans hA
  have hbA:b≤A:=(le_max_right _ _).trans hA
  constructor
  · simpa only [div_eq_mul_inv] using hl A haA
  · have hev : ∀ᶠ n:ℕ in atTop,∃ R:Row n,
        rowTail R A≤C*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A) :=
      (hu A hbA).mono fun n hn=>⟨chebRow n,hn⟩
    simpa only [div_eq_mul_inv] using (E_le_of_eventually_le hev)

theorem erdos1968_p68_eventually_positive : ∀ᶠ A:ℝ in atTop,0<E A := by
  obtain ⟨c,A₀,hc,hA₀,h⟩:=E_sharp_lower
  filter_upwards [eventually_ge_atTop A₀] with A hA
  have hApos:=hA₀.trans_le hA
  exact (show 0<c*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A) by positivity).trans_le (h A hA)

#print axioms E_eq_sup_eventual_polynomials
#print axioms erdos1968_p68_sharp_order
#print axioms erdos1968_p68_eventually_positive
#print axioms actual_polynomial_eventual_lower
end Erdos1968Tail
