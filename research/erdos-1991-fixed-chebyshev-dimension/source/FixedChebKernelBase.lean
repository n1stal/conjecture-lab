module
public import CesaroChebFormula
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset
open scoped BigOperators Classical

abbrev Data := (n : ℕ) → Fin n → ℝ

def rowEval (u : Data) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, u n i * (cardPoly (chebRow n) i).eval (Real.cos t)

def pref (N r : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ q ∈ Finset.range r, g (N+q)) / (N:ℝ)

def rad (k j : ℕ) : ℝ := Real.pi*(2:ℝ)^j/(2:ℝ)^k

def shellPref (N r : ℕ) (H : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  pref N r (fun n => Real.cos ((n:ℝ)*t)*H n t)

def cell (a b : ℝ) (d i : ℕ) : Set ℝ :=
  Set.Icc (a+(b-a)*(i:ℝ)/(2:ℝ)^d) (a+(b-a)*((i:ℝ)+1)/(2:ℝ)^d)

def lam (j : ℕ) : ℝ := 1/(2:ℝ)^(j/32)

def delay (D j : ℕ) : ℕ := D+j/32

def BoundedData (u : Data) : Prop := ∀ n i, |u n i|≤1

end Erdos1991Cesaro.FixedCheb
