module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter Finset Polynomial
open scoped BigOperators Topology ENNReal

/-- The actual entire power series, with real coefficient sequence. -/
def series (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (a k:ℂ)*z^k

def realSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, a k*x^k

def partialPoly (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n+1), Polynomial.C (a k)*Polynomial.X^k

def partialValue (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), a k*x^k

/-- A quantitative coefficient upper bound ensures infinite radius, while
strict positivity, including the constant term, is preserved. -/
def PositiveCoeffs (a : ℕ → ℝ) : Prop :=
  a 0=1 ∧ ∀ k, 0<a k ∧ (0<k → a k≤((k:ℝ)^k)⁻¹)

/-- The genuine maximum modulus of the actual complex entire function. -/
def maxModulus (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ z : ℂ, ‖z‖=r ∧ u=‖series a z‖}

/-- Denominator polynomials of degree at most n without a pole on the
positive half-axis. A denominator with a zero there cannot give finite
uniform approximation to a positive reciprocal target. -/
def Admissible (P : Polynomial ℝ) (n : ℕ) : Prop :=
  P.natDegree≤n ∧ ∀ x:ℝ, 0≤x → P.eval x ≠ 0

/-- Exact extended nonnegative uniform error of reciprocal approximation on
the whole real half-axis; no finite test grid or polynomial proxy. -/
def errorEN (g : ℝ → ℝ) (P : Polynomial ℝ) : ℝ≥0∞ :=
  ⨆ x : {x:ℝ // 0≤x}, ENNReal.ofReal |(g x)⁻¹-(P.eval (x:ℝ))⁻¹|

/-- The actual best error over every admissible real polynomial. -/
def approximationError (g : ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : Polynomial ℝ // Admissible P n}, errorEN g P

def rootError (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  (approximationError g n).toReal ^ ((n:ℝ)⁻¹)

end ErdosReddy1976
