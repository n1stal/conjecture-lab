module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.IntervalCases
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

abbrev Series := PowerSeries ℤ

def dominates (f g:Series):Prop := ∀ n:ℕ, |coeff n g|≤coeff n f

def dimNum (p q:ℕ)(f:Series):Series := (1-X)^(p+q)*f
def involNum (p q:ℕ)(f:Series):Series := (1-X)^p*(1+X)^q*f


def actualCone {d:ℕ}(V:Finset (Fin d→ℤ))(z:Fin d→ℤ):Prop :=
  ∃ a:V→ℝ,(∀v,0≤a v) ∧
    ∀ i,(z i:ℝ)=∑ v:V,a v*((v.val i:ℤ):ℝ)

def pointsAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(k:ℕ) :=
  {z:Fin d→ℤ // actualCone V z ∧ z height=(k:ℤ)}

def fixedAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(k:ℕ) :=
  {z:pointsAt V height k // σ.mulVec z.val=z.val}

def actualCount {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(m:ℕ):Series :=
  PowerSeries.mk fun k=>(Nat.card (pointsAt V height (m*k)):ℤ)

def actualFixedSeries {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ):Series :=
  PowerSeries.mk fun k=>(Nat.card (fixedAt V height σ (m*k)):ℤ)

def plusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):ℕ :=
  d-((σ.map (fun x:ℤ=>(x:ℝ)))-1).rank

def minusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):ℕ :=
  d-((σ.map (fun x:ℤ=>(x:ℝ)))+1).rank

def actualEffective {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ):Prop :=
  dominates (dimNum (plusMultiplicity σ) (minusMultiplicity σ) (actualCount V height m))
    (involNum (plusMultiplicity σ) (minusMultiplicity σ) (actualFixedSeries V height σ m))

universe uR
def rays (R:Type uR) [hZ:Zero R] [hO:One R] : Fin 8→Fin 7→R :=
  ![![1,0,0,0,0,0,1],![0,0,0,1,0,0,1],
    ![0,0,1,0,0,0,1],![0,0,0,0,0,1,1],
    ![0,1,0,1,1,0,1],![1,1,0,0,1,0,1],
    ![0,0,1,1,1,0,1],![1,1,0,0,0,1,1]]

def exampleVertices : Finset (Fin 7→ℤ) := Finset.univ.image (rays ℤ)

def swapIndex : Fin 7→Fin 7 := ![3,4,5,0,1,2,6]

def exampleSigma : Matrix (Fin 7) (Fin 7) ℤ := fun i j=>if swapIndex i=j then 1 else 0

theorem clarke_odd_dilates {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ)(hm:0<m)(ho:Odd m)
    (h:actualEffective V height σ 1):actualEffective V height σ m := by sorry

theorem clarke_all_dilates_p_ge_q {d:ℕ}
    (V:Finset (Fin d→ℤ))(height:Fin d)(σ:Matrix (Fin d) (Fin d) ℤ)
    (m:ℕ)(hm:0<m)(h:actualEffective V height σ 1)
    (hpq:minusMultiplicity σ≤plusMultiplicity σ):
    actualEffective V height σ m := by sorry

theorem clarke_example_effective_exact (m:ℕ)(hm:0<m):
    actualEffective exampleVertices 6 exampleSigma m ↔ 2≤m := by sorry

def HNum (p:ℕ)(g:Series):Series := (1-X^2)^p*g

def raySet {d:ℕ} (V:Finset (Fin d→ℤ)):Set (Fin d→ℝ):=
  {x | ∃v∈V,∀j,x j=(v j:ℝ)}

structure ValidInvolution {d:ℕ} (V:Finset (Fin d→ℤ)) (height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Prop where
  nonempty:V.Nonempty
  heightOne:∀v∈V,v height=1
  square:σ*σ=1
  heightPreserving:∀z,(σ.mulVec z) height=z height
  invariant:∀v∈V,σ.mulVec v∈V
  full:Submodule.span ℝ (raySet V)=⊤

def actualDimension {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  dimNum (plusMultiplicity σ) (minusMultiplicity σ) (actualCount V height 1)

def actualTrace {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  involNum (plusMultiplicity σ) (minusMultiplicity σ) (actualFixedSeries V height σ 1)

def actualFixedNumerator {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  HNum (plusMultiplicity σ) (actualFixedSeries V height σ 1)

def coefficientInequality {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Prop :=
  if minusMultiplicity σ≤plusMultiplicity σ then
    ∀r:ℕ,coeff r (actualFixedNumerator V height σ)≤
      coeff r ((1+X)^(plusMultiplicity σ-minusMultiplicity σ)*actualDimension V height σ)
  else
    ∀r:ℕ,coeff r ((1+X)^(minusMultiplicity σ-plusMultiplicity σ)*actualFixedNumerator V height σ)≤
      coeff r (actualDimension V height σ)

theorem clarke_balanced_realization {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(h:ValidInvolution V height σ)
    (hpq:minusMultiplicity σ≤plusMultiplicity σ):
    ∃ (d':ℕ)(W:Finset (Fin d'→ℤ))(height':Fin d')(τ:Matrix (Fin d') (Fin d') ℤ),
      d'=d+(plusMultiplicity σ-minusMultiplicity σ) ∧ ValidInvolution W height' τ ∧
      plusMultiplicity τ=minusMultiplicity τ ∧
      actualDimension W height' τ=(1+X)^(plusMultiplicity σ-minusMultiplicity σ)*actualDimension V height σ ∧
      actualTrace W height' τ=actualFixedNumerator V height σ := by sorry

theorem clarke_conjecture_8_5_from_corollary_4_4
    (known:∀ {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
      (σ:Matrix (Fin d) (Fin d) ℤ),ValidInvolution V height σ→
      plusMultiplicity σ≤minusMultiplicity σ→actualEffective V height σ 1)
    {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(σ:Matrix (Fin d) (Fin d) ℤ)
    (h:ValidInvolution V height σ):coefficientInequality V height σ := by sorry

end
end ClarkeDilates
