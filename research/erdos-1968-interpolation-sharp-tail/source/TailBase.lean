module
public import CesaroChebBase
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro

abbrev Row := Erdos1991Cesaro.Row
abbrev node := @Erdos1991Cesaro.node

/-- The actual strict real superlevel measure in the original x-coordinate. -/
def tailMeasure (A : ℝ) (p : ℝ[X]) : ℝ :=
  volume.real {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ A < |p.eval x|}

def admissibleTail {n : ℕ} (R : Row n) (p : ℝ[X]) : Prop :=
  p.natDegree < n ∧ ∀ i : Fin n, |p.eval (node R i)| ≤ 1

def rowTail {n : ℕ} (R : Row n) (A : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p : ℝ[X], admissibleTail R p ∧ v = tailMeasure A p}

def lowerEnvelope (n : ℕ) (A : ℝ) : ℝ :=
  sInf (Set.range fun R : Row n => rowTail R A)

def E (A : ℝ) : ℝ := Filter.liminf (fun n : ℕ => lowerEnvelope n A) atTop

/-- The actual rational Cauchy transform; values at its finite real poles do not affect Lebesgue integrals. -/
def cauchyTransform {n : ℕ} (a w : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) / (z - (a i : ℂ))

def poissonKernel (h t : ℝ) : ℝ := h / (Real.pi * (h^2 + t^2))

def rowNodal {n : ℕ} (R : Row n) : ℝ[X] :=
  Lagrange.nodal Finset.univ (node R)

def rowRawWeight {n : ℕ} (R : Row n) (i : Fin n) : ℝ :=
  Lagrange.nodalWeight Finset.univ (node R) i

def rowWeightSum {n : ℕ} (R : Row n) : ℝ := ∑ i, |rowRawWeight R i|

def rowSignedWeight {n : ℕ} (R : Row n) (i : Fin n) : ℝ :=
  rowRawWeight R i / rowWeightSum R

def rowWeight {n : ℕ} (R : Row n) (i : Fin n) : ℝ :=
  |rowRawWeight R i| / rowWeightSum R

def rowM {n : ℕ} (R : Row n) : ℂ → ℂ :=
  cauchyTransform (node R) (rowWeight R)

def rowG {n : ℕ} (R : Row n) : ℂ → ℂ :=
  cauchyTransform (node R) (rowSignedWeight R)

def rowGamma {n : ℕ} (R : Row n) (h x : ℝ) : ℝ :=
  ∑ i, rowWeight R i * h / (h^2 + (x-node R i)^2)

def scaleR (Δ : ℝ) : ℝ := Real.exp Δ

def scaleL (Δ : ℝ) (j : ℕ) : ℝ := (j:ℝ) * Δ

def scaleEta (Δ : ℝ) (j : ℕ) : ℝ := Real.exp (-scaleL Δ j)

/-- Finite lower Riemann sum of the smoothed harmonic sum. -/
def scaleJ {n : ℕ} (R : Row n) (Δ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (Δ / scaleR Δ) * ∑ k ∈ Finset.range j, rowGamma R (scaleEta Δ (k+1)) x

def scaleWeight {n : ℕ} (R : Row n) (Δ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  rowGamma R (scaleEta Δ j) x / scaleJ R Δ j x

def scaleBad {n : ℕ} (R : Row n) (t Δ : ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ (∀ i : Fin n, x ≠ node R i) ∧
    t * ‖rowG R (x:ℂ)‖ < scaleJ R Δ j x}

def scaleW {n : ℕ} (R : Row n) (t β h Δ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  scaleJ R Δ j x / (t * β * rowGamma R h x)

def scaleZ {n : ℕ} (R : Row n) (h x y : ℝ) : ℝ :=
  ‖rowG R (y:ℂ)‖ / rowGamma R h x

/-- Unweighted finite mean of real convolution kernels at the geometric scales. -/
def scaleKernel (Δ : ℝ) (j : ℕ) (offset d : ℝ) : ℝ :=
  (j:ℝ)⁻¹ * ∑ k ∈ Finset.range j, poissonKernel (scaleEta Δ (k+1)-offset) d

def conv (k f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, k (x-y) * f y

def innerConv (k f g : ℝ → ℝ) : ℝ := ∫ x, conv k f x * g x

def centralInterval : Set ℝ := Set.Icc (-(1/2:ℝ)) (1/2)

def intervalIndicator (s : Set ℝ) : ℝ → ℝ := s.indicator (fun _ => 1)

/-- Lower-bound transport slack, with the truncated variable window and true Poisson integrals. -/
def scaleSlack {n : ℕ} (R : Row n) (t β h Δ : ℝ) (j : ℕ) : ℝ :=
  ∫ x in centralInterval, ∫ y, poissonKernel h (x-y) *
    max 0 (min 2 (scaleW R t β h Δ j x) - scaleZ R h x y)

end Erdos1968Tail
