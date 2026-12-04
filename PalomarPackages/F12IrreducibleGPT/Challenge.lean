module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Set
namespace HybridGPT.Statement

-- Only proof-free ordinary coordinate definitions: the independent Challenge
-- and target-side definitions have this byte-identical prefix.
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

abbrev Vec (ι:Type*) := ι→ℝ
abbrev Ket (ι:Type*) := ι→ℂ
abbrev Op (ι:Type*) := Matrix ι ι ℂ
abbrev Q := Fin 2
abbrev P := Fin 4
abbrev QQ := Q × Q
abbrev PP := P × P
abbrev D := Fin 5
abbrev LI := P × D
abbrev BI := LI × LI
abbrev L := Vec LI
abbrev AB := Vec BI

def tensor {ι κ:Type*} (a:Vec ι) (b:Vec κ) : Vec (ι × κ) :=
  fun ij=>a ij.1*b ij.2

def projectedProducts {ι κ:Type*} (s:Set (Vec ι)) (t:Set (Vec κ)) : Set (Vec (ι × κ)) :=
  {x | ∃a∈s,∃b∈t,x=tensor a b}

def norm2 {ι:Type*} [Fintype ι] (u:Ket ι) : ℝ := ∑ i,Complex.normSq (u i)

def unitKet {ι:Type*} [Fintype ι] (u:Ket ι) : Prop := norm2 u=1

def projector {ι:Type*} (u:Ket ι) : Op ι := fun i j=>u i*star (u j)

def pauli (p:P) : Op Q := fun i j=>
  if p=0 then if i=j then 1 else 0
  else if p=1 then if i=j then 0 else 1
  else if p=2 then if i=j then 0 else if i=0 then -Complex.I else Complex.I
  else if i=j then if i=0 then 1 else -1 else 0

def pauliPair (p:PP) : Op QQ := pauli p.1 ⊗ₖ pauli p.2

def qcoord (u:Ket Q) : Vec P :=
  fun p=>(Matrix.trace (projector u*pauli p)).re

def qqcoord (u:Ket QQ) : Vec PP :=
  fun p=>(Matrix.trace (projector u*pauliPair p)).re

def diskCircle (z:ℂ) : Prop := Complex.normSq z=1

def gval (z w:ℂ) : Vec D :=
  fun i=>if i=0 then 1 else if i=1 then z.re else if i=2 then z.im else
    if i=3 then w.re else w.im

def qGen : Set (Vec P) := {x | ∃u:Ket Q,unitKet u ∧ x=qcoord u}
def gGen : Set (Vec D) := {x | ∃z w:ℂ,diskCircle z ∧ diskCircle w ∧ x=gval z w}
def localGen : Set L := projectedProducts qGen gGen

def localStates : Set L := convexHull ℝ localGen

def jointWord (u:Ket QQ) (z w z' w':ℂ) : AB :=
  fun p=>qqcoord u (p.1.1,p.2.1)*gval z w p.1.2*gval z' w' p.2.2

def jointGen : Set AB :=
  {a | ∃ (u:Ket QQ) (z w z' w':ℂ), unitKet u ∧ diskCircle z ∧ diskCircle w ∧
    diskCircle z' ∧ diskCircle w' ∧ a=jointWord u z w z' w'}

def jointStates : Set AB := convexHull ℝ jointGen

def zeroL : LI := (0,0)
def unitL : L := Pi.single zeroL 1
def normalizeL (x:L) : ℝ := x zeroL
def normalizeAB (x:AB) : ℝ := x (zeroL,zeroL)

def localCone : Set L := {x | ∃r:ℝ,0≤r ∧ ∃p∈localStates,x=r • p}

def separable : Set AB := convexHull ℝ (projectedProducts localStates localStates)

def score {ι:Type*} [Fintype ι] (e x:Vec ι) : ℝ := ∑ i,e i*x i

def effect {ι:Type*} [Fintype ι] (Ω:Set (Vec ι)) (e:Vec ι) : Prop :=
  ∀x∈Ω,0≤score e x ∧ score e x≤1

def productScore (e f:L) (x:AB) : ℝ := score (tensor e f) x

def conditionB (e:L) (x:AB) : L := fun j=>∑ i,e i*x (i,j)
def conditionA (f:L) (x:AB) : L := fun i=>∑ j,f j*x (i,j)

-- Literal product of arbitrary real linear local maps on complete tensor coordinates.
def productMove (A B:L→ₗ[ℝ]L) (x:AB) : AB :=
  fun ij=>∑ kl :LI × LI,
    A (Pi.single kl.1 1) ij.1*B (Pi.single kl.2 1) ij.2*x kl

def swapMove (x:AB) : AB := fun ij=>x (ij.2,ij.1)

def localCoefficients (G:Set (L→ₗ[ℝ]L)) : Set (Vec (LI × LI)) :=
  {M | ∃T∈G,M=(fun ij=>T (Pi.single ij.2 1) ij.1)}

def reversibleGroup {ι:Type*} (Ω:Set (Vec ι))
    (G:Set (Vec ι→ₗ[ℝ]Vec ι)) : Prop :=
  LinearMap.id∈G ∧
  (∀S T, S∈G→T∈G→S.comp T∈G) ∧
  (∀T∈G, ∃S∈G,S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id) ∧
  (∀T∈G,∀x∈Ω,T x∈Ω)

-- We require only midpoint-affinity, so exclusion is stronger than exclusion
-- of a linear GPT embedding into any finite-dimensional complex quantum cone.
def hasQuantumEmbedding {ι:Type*} [Fintype ι] (Ω:Set (Vec ι)) (d:ℕ) : Prop :=
  ∃ (ρ : Vec ι→Op (Fin d)) (E : Vec ι→Op (Fin d)),
    (∀x∈Ω,(ρ x).PosSemidef) ∧
    (∀x∈Ω,Matrix.trace (ρ x)=1) ∧
    (∀x y:Vec ι,x∈Ω→y∈Ω→
      ρ ((1/2:ℝ) • x+(1/2:ℝ) • y)=(1/2:ℝ) • ρ x+(1/2:ℝ) • ρ y) ∧
    (∀e, effect Ω e→(E e).PosSemidef) ∧
    (∀e, effect Ω e→(1-E e).PosSemidef) ∧
    (∀e x,effect Ω e→x∈Ω→(Matrix.trace (E e*ρ x)).re=score e x)

def coneIrreducible : Prop :=
  ∀(C D':Set L)(U V:Submodule ℝ L),Disjoint U V→
    (∀x∈C,x∈localCone ∧ x∈U)→(∀x∈D',x∈localCone ∧ x∈V)→
    (∃x∈C,x≠0)→(∃x∈D',x≠0)→¬(∀x∈localCone,∃y∈C,∃z∈D',x=y+z)

def stateGeometry : Prop :=
  IsCompact localStates ∧ IsCompact jointStates ∧
  Convex ℝ localStates ∧ Convex ℝ jointStates ∧
  localStates.Nonempty ∧ jointStates.Nonempty ∧
  (∀x∈localStates,normalizeL x=1) ∧
  (∀x∈jointStates,normalizeAB x=1) ∧
  Submodule.span ℝ localStates=⊤ ∧ Submodule.span ℝ jointStates=⊤ ∧
  Module.finrank ℝ L=20 ∧ Module.finrank ℝ AB=400 ∧
  (∀x:L,x∈localCone→-x∈localCone→x=0) ∧
  (∀x y:L,x∈localCone→y∈localCone→x+y∈localCone) ∧
  (∀ r:ℝ,0≤r→∀ x:L,x∈localCone→(r • x)∈localCone) ∧
  coneIrreducible ∧ localStates.extremePoints ℝ=localGen

def compositionGeometry : Prop :=
  (∀f:L→ₗ[ℝ]ℝ,(∀x∈localStates,0≤f x ∧ f x≤1)→
    ∃e:L,effect localStates e ∧ ∀x:L,f x=score e x) ∧
  (∀a b:L,a∈localStates→b∈localStates→tensor a b∈jointStates) ∧
  (∀e f:L,effect localStates e→effect localStates f→∀x∈jointStates,
    0≤productScore e f x ∧ productScore e f x≤1) ∧
  (∀e f a b:L,productScore e f (tensor a b)=score e a*score f b) ∧
  (∀x y:AB,(∀e f:L,effect localStates e→effect localStates f→
    productScore e f x=productScore e f y)→x=y) ∧
  (∀e:L,effect localStates e→∀x∈jointStates,0<productScore e unitL x→
    (((1/productScore e unitL x):ℝ) • conditionB e x)∈localStates) ∧
  (∀f:L,effect localStates f→∀x∈jointStates,0<productScore unitL f x→
    (((1/productScore unitL f x):ℝ) • conditionA f x)∈localStates)

def nonProductOrSwap (T:AB→ₗ[ℝ]AB) : Prop :=
  ∀A B:L→ₗ[ℝ]L,
    (¬∀x:AB,T x=productMove A B x) ∧
    (¬∀x:AB,T x=productMove A B (swapMove x)) ∧
    (¬∀x:AB,T x=swapMove (productMove A B x))

def dynamicsGeometry : Prop :=
  ∃ (localGroup:Set (L→ₗ[ℝ]L)) (jointGroup:Set (AB→ₗ[ℝ]AB)),
    reversibleGroup localStates localGroup ∧ reversibleGroup jointStates jointGroup ∧
    IsConnected (localCoefficients localGroup) ∧ IsCompact (localCoefficients localGroup) ∧
    (∀a b:L,a∈localStates.extremePoints ℝ→b∈localStates.extremePoints ℝ→
      ∃T∈localGroup,T a=b) ∧
    (∀A B:L→ₗ[ℝ]L,A∈localGroup→B∈localGroup→
      ∃T∈jointGroup,∀x:AB,T x=productMove A B x) ∧
    (∃ T∈jointGroup,∃a∈localStates.extremePoints ℝ,
      T (tensor a a)∈jointStates ∧ T (tensor a a)∉separable ∧ nonProductOrSwap T)

def literalF12Counterexample : Prop :=
  stateGeometry ∧ compositionGeometry ∧ dynamicsGeometry ∧
  (∀d:ℕ,¬hasQuantumEmbedding localStates d) ∧
  (∀d:ℕ,¬hasQuantumEmbedding jointStates d)

end HybridGPT.Statement

namespace HybridGPT
/-- The strengthened irreducible F12 statement, including composite-only
nonembeddability, on actual normalized complex qubit/disk hybrid states,
full effects, and literal product dynamics. -/
theorem palomar_main_result : Statement.literalF12Counterexample := by
  sorry
end HybridGPT
