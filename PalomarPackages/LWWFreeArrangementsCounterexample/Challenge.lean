module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Fintype.Pi
@[expose] public section
namespace LWWFreeClaim
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section

abbrev S := MvPolynomial (Fin 4) ℝ
abbrev Vectors := Fin 4→S
abbrev VG := Fin 4→ℝ

/-- Two arrangements: three triangles with a common edge, or a chain of three triangles. -/
def edges (chain:Bool):Fin 7→Fin 5×Fin 5 :=
  if chain then ![(1,0),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3)]
  else ![(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]

def Xv (i:Fin 5):S := @Fin.cases 4 (fun _j : Fin 5=>S) 0 MvPolynomial.X i
def delta (i j:Fin 5):S := Xv i-Xv j
def factor (chain:Bool)(e:Fin 7):S := delta (edges chain e).1 (edges chain e).2
def Q (chain:Bool):S:=∏ e:Fin 7,factor chain e

/-- Coordinates of an actual polynomial derivation, via partial differentiation. -/
def derive (z:Vectors)(p:S):S:=∑ i:Fin 4,z i*MvPolynomial.pderiv i p
def logarithmic (chain:Bool)(z:Vectors):Prop :=
  ∀ e:Fin 7,factor chain e ∣ derive z (factor chain e)

def degreeVec (i:Fin 4):ℕ := if i=0 then 1 else 2

/-- A genuine homogeneous free basis of the full logarithmic derivation module. -/
def freeWithDegrees (chain:Bool):Prop :=
  ∃ b:Fin 4→Vectors, LinearIndependent S b ∧
    (∀z:Vectors,logarithmic chain z ↔ z∈span S (Set.range b)) ∧
    ∀ i j:Fin 4,(b i j).IsHomogeneous (degreeVec i)

def jacobianIdeal (chain:Bool):Ideal S :=
  Ideal.span (Set.range (fun i:Fin 4=>MvPolynomial.pderiv i (Q chain)))

/-- The exact minimal graded free resolution 0→S(-8)^3→S(-6)^4→J→0,
stated as actual gradient image, relation kernel basis and degree data.
Every relation has zero constant coefficient in every coordinate. -/
def jacobianResolution (chain:Bool):Prop :=
  (∀ i:Fin 4,(MvPolynomial.pderiv i (Q chain)).IsHomogeneous 6) ∧
  (∀p:S,p∈jacobianIdeal chain ↔ ∃z:Vectors,derive z (Q chain)=p) ∧
  ∃ b:Fin 3→Vectors,LinearIndependent S b ∧
    (∀z:Vectors,derive z (Q chain)=0 ↔ z∈span S (Set.range b)) ∧
    (∀ i:Fin 3,∀j:Fin 4,(b i j).IsHomogeneous 2) ∧
    (∀z:Vectors,derive z (Q chain)=0→∀j:Fin 4,(z j).constantCoeff=0)

def realCoord (i:Fin 5):VG→ₗ[ℝ]ℝ := @Fin.cases 4 (fun _j : Fin 5=>VG→ₗ[ℝ]ℝ) 0 (fun j=>LinearMap.proj j) i
def formsReal (chain:Bool)(e:Fin 7):VG→ₗ[ℝ]ℝ :=
  realCoord (edges chain e).1-realCoord (edges chain e).2

def represents (chain:Bool)(M:Matroid (Fin 7)):Prop :=
  M.E=Set.univ ∧ ∀ A:Set (Fin 7), M.Indep A ↔ LinearIndepOn ℝ (formsReal chain) A

abbrev ChainsWithin (A:Finset (Fin 7))(k:ℕ) := {C:Fin k→Finset (Fin 7) // Monotone C ∧ ∀i,C i⊆A}
instance chainWithinFintype (A:Finset (Fin 7))(k:ℕ):Fintype (ChainsWithin A k):=Fintype.ofFinite _

/-- Literal chain characteristic evaluation at (-1,...,-1). -/
def realChainEvaluation (M:Matroid (Fin 7))(k:ℕ):ℤ :=
  ∑ C:ChainsWithin (univ:Finset (Fin 7)) k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card)*
    ∏ i:Fin k,(-1:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (C.val i:Set (Fin 7))).toNat)

/-- Negative answer to determination from exponents or graded Jacobian Betti
numbers: both have identical true free and minimal resolution data, but
their actual second chain characteristic evaluations differ. -/
theorem lazzaro_wakefield_weiss_problem_4_4 :
    (∀ chain:Bool,freeWithDegrees chain ∧ jacobianResolution chain) ∧
    (∀ chain:Bool,∀e:Fin 7,∀x:VG,MvPolynomial.aeval x (factor chain e)=formsReal chain e x) ∧
    ∃ M0 M1 : Matroid (Fin 7),
      represents false M0 ∧ represents true M1 ∧
      (M0.eRk Set.univ).toNat=4 ∧ (M1.eRk Set.univ).toNat=4 ∧
      realChainEvaluation M0 2=277 ∧ realChainEvaluation M1 2=269 := by
  sorry

end
end LWWFreeClaim
