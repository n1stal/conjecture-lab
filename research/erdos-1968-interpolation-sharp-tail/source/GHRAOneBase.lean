module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Finset Polynomial
open scoped BigOperators Classical ENNReal Topology

namespace GHRAOne

variable {K : Set ℂ}

/-- The ordered off-diagonal distance product; it is the square of the
    usual Vandermonde product over unordered pairs. -/
def diameterProduct (n : ℕ) (x : Fin (n + 2) → K) : ℝ :=
  ∏ i : Fin (n + 2), ∏ j : Fin (n + 2),
    if i = j then 1 else dist (x i) (x j)

/-- The genuine transfinite-diameter approximant with `n+2` points.
    Ordered pairs are normalized by `(n+2)(n+1)`, equivalent to the
    customary normalization `2/((n+2)(n+1))` for unordered pairs. -/
def transfiniteDiameter (K : Set ℂ) (n : ℕ) : ℝ :=
  (sSup (Set.range (diameterProduct (K := K) n))) ^
    (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)))

/-- Logarithmic capacity one, defined by the actual transfinite diameter. -/
def CapacityOne (K : Set ℂ) : Prop :=
  Tendsto (transfiniteDiameter K) atTop (𝓝 1)

/-- The ordinary real logarithm is only used for atomless laws and
    integrals with finite absolute logarithmic energy. It is not an
    extended-valued diagonal convention. -/
def logKernel (x y : K) : ℝ := Real.log (dist x y)

/-- True truncation of the singular logarithmic kernel; its diagonal
    value is exactly `-R`, so no identification of log(0) with zero is
    made in obtaining a finite-energy atomless equilibrium. -/
def truncKernel (R : ℕ) (x y : K) : ℝ :=
  Real.log (max (dist x y) (Real.exp (-(R : ℝ))))

def logPotential (μ : Measure K) (x : K) : ℝ :=
  ∫ y, logKernel x y ∂μ

def truncEnergy (μ : Measure K) (R : ℕ) : ℝ :=
  ∫ xy : K × K, truncKernel R xy.1 xy.2 ∂(μ.prod μ)

def logEnergy (μ : Measure K) : ℝ :=
  ∫ xy : K × K, logKernel xy.1 xy.2 ∂(μ.prod μ)

def LogRows (μ : Measure K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂μ,
    Integrable (logKernel x) μ ∧
    (∫ y, |logKernel x y| ∂μ) ≤ B

def Equilibrium (μ : Measure K) : Prop :=
  IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ LogRows μ ∧
    ∀ᵐ x ∂μ, logPotential μ x = 0

def PositiveLaw (μ : Measure K) (ε : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
  (∀ᵐ x ∂μ, Integrable (logKernel x) μ) ∧
    ∃ γ : ℝ, 0 < γ ∧
      1 - ε < μ.real {x | γ ≤ logPotential μ x}

/-- The actual open unit polynomial lemniscate. -/
def lemniscate (p : Polynomial ℂ) : Set ℂ :=
  {z | ‖p.eval z‖ < 1}

/-- The actual distinct topological connected components. -/
def componentFamily (p : Polynomial ℂ) : Set (Set ℂ) :=
  {s | ∃ z ∈ lemniscate p, s = connectedComponentIn (lemniscate p) z}

def componentCount (p : Polynomial ℂ) : ℕ := (componentFamily p).ncard

/-- Actual monic degree-n polynomials with all complex roots in K. -/
def admissible (K : Set ℂ) (n : ℕ) (p : Polynomial ℂ) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ ∀ z : ℂ, p.eval z = 0 → z ∈ K

def maxComponentCount (K : Set ℂ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Polynomial ℂ, admissible K n p ∧ componentCount p = m}

/-- Real logarithmic kernel is measurable including its chosen real value
    on the diagonal. Atomlessness is required before using it as energy. -/
theorem measurable_logKernel : Measurable (fun xy : K × K => logKernel xy.1 xy.2) :=
  Real.measurable_log.comp (continuous_fst.dist continuous_snd).measurable

theorem logKernel_comm (x y : K) : logKernel x y = logKernel y x := by
  simp [logKernel, dist_comm]

theorem continuous_truncKernel (R : ℕ) :
    Continuous (fun xy : K × K => truncKernel R xy.1 xy.2) := by
  apply Real.continuousOn_log.comp_continuous
    ((continuous_fst.dist continuous_snd).max continuous_const)
  intro xy
  exact ne_of_gt ((Real.exp_pos _).trans_le (le_max_right _ _))

theorem truncKernel_diag (R : ℕ) (x : K) :
    truncKernel R x x = -(R : ℝ) := by
  rw [truncKernel, dist_self, max_eq_right (Real.exp_pos _).le, Real.log_exp]

theorem logKernel_le_truncKernel (R : ℕ) {x y : K} (h : x ≠ y) :
    logKernel x y ≤ truncKernel R x y := by
  exact Real.log_le_log (dist_pos.mpr h) (le_max_left _ _)

theorem stronglyMeasurable_logPotential (μ : Measure K) [SFinite μ] :
    StronglyMeasurable (logPotential μ) := by
  exact measurable_logKernel.stronglyMeasurable.integral_prod_right'

theorem measurable_logPotential (μ : Measure K) [SFinite μ] :
    Measurable (logPotential μ) :=
  (stronglyMeasurable_logPotential μ).measurable

end GHRAOne
