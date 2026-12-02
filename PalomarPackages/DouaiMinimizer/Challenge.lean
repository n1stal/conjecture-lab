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
def K(n:ℕ):ℕ:=Nat.rec (motive:=fun _index:ℕ=>ℕ) 1 (fun _index x=>x*(x+1)) n
/-- Denominators of the coordinate intercepts of the source's maximal-volume simplex, translated by (-1,...,-1). -/
def maxWidth (m:ℕ)(i:Fin (m+2)):ℕ:=if i.val<m+1 then K i.val+1 else 2*K (m+1)
/-- Its integral outward height-one normals, in the standard lattice. -/
noncomputable def maxNormals(m:ℕ):Finset (Fin (m+2)→ℤ):=
  insert (fun j=>(2*K (m+1):ℤ)/(maxWidth m j:ℤ))
    (univ.image (fun i j:Fin (m+2)=>if j=i then (-1:ℤ) else 0))
/-- Predicted least variance excess in dimension m+2. -/
noncomputable def sylvesterExcess(m:ℕ):ℝ:=
  (1-(∑i∈range (m+1),(1/((K i:ℝ)+1))^2)+1/(K (m+1):ℝ)^2)/((12:ℕ):ℝ)
theorem douai_conjecture_3_12_2 (m:ℕ)(hm:2≤m):
    IsLeast (inDimension (m+1)) (sylvesterExcess m) ∧
    ∃H:ℤ[X], Numerator (maxNormals m) H ∧ excess (m+2) H=sylvesterExcess m := by
  sorry
end DouaiProblem
