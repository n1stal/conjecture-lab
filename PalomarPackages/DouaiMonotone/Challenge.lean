module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace DouaiProblem
open Finset Polynomial
/-- The nonempty H-presentation at lattice height one equals the convex hull of V.
Both facets and vertices are given in the standard integer lattice. Redundancies are allowed. -/
def ReflexiveData {d:ℕ} (V A:Finset (Fin d→ℤ)):Prop:=
  A.Nonempty ∧
  (∀u∈A,∀v∈V,(∑j:Fin d,(u j:ℝ)*(v j:ℝ))≤1) ∧
  ∀x:Fin d→ℝ,(∀u∈A,(∑j:Fin d,(u j:ℝ)*x j)≤1) →
    ∃c:(Fin d→ℤ)→ℝ,(∀v∈V,0≤c v) ∧ (∀j,(∑v∈V,c v*(v j:ℝ))=x j) ∧ (∑v∈V,c v)=1
/-- Number of lattice points satisfying all normal inequalities at dilation k. -/
noncomputable def L {d:ℕ}(A:Finset (Fin d→ℤ))(k:ℕ):ℕ:=
  Nat.card {z:Fin d→ℤ//∀u∈A,(∑j:Fin d,u j*z j)≤(k:ℤ)}
/-- Coefficientwise H(t)=(1−t)^(d+1) Σ_{k≥0} L(k)t^k. -/
def Numerator {d:ℕ}(A:Finset (Fin d→ℤ))(H:ℤ[X]):Prop:=
  ∀ k:ℕ,H.coeff k=((1-X)^(d+1)*(∑j∈range (k+1),C (L A j:ℤ)*X^j)).coeff k
noncomputable def excess(d:ℕ)(H:ℤ[X]):ℝ:=
  ((∑i∈H.support,(H.coeff i:ℚ)*((i:ℚ)-(d:ℚ)/2)^2):ℚ)/(↑(∑i∈H.support,(H.coeff i:ℚ)):ℝ)-(d:ℝ)/12
def inDimension(m:ℕ):Set ℝ:={r|∃V A:Finset (Fin (m+1)→ℤ),∃H:ℤ[X],ReflexiveData V A ∧ Numerator A H ∧ r=excess (m+1) H}
noncomputable def leastExcess(m:ℕ):ℝ:=sInf (inDimension m)
theorem douai_conjecture_3_12_1 :
    Antitone leastExcess ∧ ∀m:ℕ, leastExcess m ∈ inDimension m ∧ ∃ q:ℚ, 0<q ∧ (q:ℝ)=leastExcess m := by
  sorry
end DouaiProblem
