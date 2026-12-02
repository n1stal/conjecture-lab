module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Dimension.Finite
@[expose] public section
namespace LWWAlgebraClaim
open Finset Classical Module
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
universe u v
variable {E:Type u} [hF:Fintype E] [hD:DecidableEq E]
abbrev Grade (m:ℕ) := (Fin m→ℕ×ℕ)×ℕ
abbrev Var (m:ℕ):Type := (Fin m×Bool)⊕Unit
def pVar {m:ℕ}(i:Fin m):Var m := Sum.inl (i,false)
def qVar {m:ℕ}(i:Fin m):Var m := Sum.inl (i,true)
def baseVar (m:ℕ):Var m := Sum.inr ()
def gradeMonomial {m:ℕ}(d:Grade m):MvPolynomial (Var m) ℤ :=
  MvPolynomial.X (baseVar m)^d.2 *
    ∏ i:Fin m,MvPolynomial.X (pVar i)^(d.1 i).1*MvPolynomial.X (qVar i)^(d.1 i).2
def rk (M:Matroid E)(A:Finset E):ℕ := (M.eRk (A:Set E)).toNat
abbrev ChainsWithin (A:Finset E)(k:ℕ) := {C:Fin k→Finset E // Monotone C ∧ ∀i,C i⊆A}
instance chainWithinFintype (A:Finset E)(k:ℕ):Fintype (ChainsWithin A k):=Fintype.ofFinite _
def termR {R:Type v}[hR:CommRing R](M:Matroid E)(B:Finset E)(t:R):R := (-1:R)^(B.card+rk M B)*t^rk M B
def literalNorm {R:Type v}[hR:CommRing R](M:Matroid E)(A:Finset E)(ts:List R):R :=
  ∑ C:ChainsWithin A ts.length,∏ i:Fin ts.length,termR M (C.val i) (ts.get i.rev)
def varList {R:Type v} : (m:ℕ)→(Fin m→R)→(Fin m→R)→Bool→R→List R :=
  Nat.rec (motive:=fun n=>(Fin n→R)→(Fin n→R)→Bool→R→List R)
    (fun _p _q odd t=>if odd then [t] else [])
    (fun n rec p q odd t=>q (Fin.last n)::p (Fin.last n)::rec (fun i=>p i.castSucc) (fun i=>q i.castSucc) odd t)
def normalizedChainPolynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):
    MvPolynomial (Var m) ℤ :=
  literalNorm M U (varList m (fun i=>MvPolynomial.X (pVar i))
    (fun i=>MvPolynomial.X (qVar i)) odd (MvPolynomial.X (baseVar m)))

variable [hO:LinearOrder E]

theorem lazzaro_wakefield_weiss_problem_4_2_corrected
    (M:Matroid E)(hG:M.E=Set.univ)(m:ℕ)(odd:Bool):
    ∃ (A:Type u) (r:CommRing A) (a:@Algebra ℚ A _ r.toSemiring),
      letI := r
      letI := a
      ∃ (G:Grade m→Submodule ℚ A) (D:Finset (Grade m)),
        Module.Finite ℚ A ∧ DirectSum.IsInternal G ∧ (1:A)∈G 0 ∧
        (∀ d e (x y:A), x∈G d→y∈G e→x*y∈G (d+e)) ∧
        (∀ d, d∉D→finrank ℚ (G d)=0) ∧
        (∀ d∈D, odd=false→d.2=0) ∧
        (∑ d∈D,MvPolynomial.C (finrank ℚ (G d):ℤ)*gradeMonomial d)=normalizedChainPolynomial M univ m odd := by sorry

end
end LWWAlgebraClaim
