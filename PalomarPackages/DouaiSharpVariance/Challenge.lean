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
def values:Set ℝ:={r|∃m:ℕ,∃V A:Finset (Fin (m+1)→ℤ),∃H:ℤ[X],ReflexiveData V A ∧ Numerator A H ∧ r=excess (m+1) H}
/-- Sylvester denominators: (K_i+1)_i = 2,3,7,43,1807,.... -/
def K(n:ℕ):ℕ:=Nat.rec (motive:=fun _index:ℕ=>ℕ) 1 (fun _index x=>x*(x+1)) n
noncomputable def c:ℝ:=(1-∑'i:ℕ,(1/((K i:ℝ)+1))^2)/12
end DouaiProblem

namespace DouaiProblem
theorem sharp_douai_variance : (∀r∈values,c<r) ∧ (sInf values=c) ∧
    ∀ε:ℝ,0<ε→∃r∈values,r<c+ε := by
  sorry
end DouaiProblem
