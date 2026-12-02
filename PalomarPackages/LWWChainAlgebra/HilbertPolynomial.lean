module
public import LiteralNorm
public import Mathlib.Algebra.MvPolynomial.Funext
@[expose] public section
namespace LWWAlgebra
open Finset Module MvPolynomial Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

/-- One pair of variables per pair of chain stages, and one terminal base
variable. The base variable is unused for even chain length. -/
abbrev Var (m:ℕ):Type := (Fin m×Bool)⊕Unit

def pVar {m:ℕ}(i:Fin m):Var m := Sum.inl (i,false)
def qVar {m:ℕ}(i:Fin m):Var m := Sum.inl (i,true)
def baseVar (m:ℕ):Var m := Sum.inr ()

def gradeMonomial {m:ℕ}(d:Grade m):MvPolynomial (Var m) ℤ :=
  MvPolynomial.X (baseVar m)^d.2 *
    ∏ i:Fin m,MvPolynomial.X (pVar i)^(d.1 i).1*MvPolynomial.X (qVar i)^(d.1 i).2

def hilbertPolynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U):
    MvPolynomial (Var m) ℤ :=
  ∑ d∈degreeSupport M U m odd,
    MvPolynomial.C (finrank ℚ (gradeSubspace M U m odd hG hU d):ℤ)*gradeMonomial d

/-- The source's literal normalized chain subset expansion as a multivariate polynomial. -/
def normalizedChainPolynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):
    MvPolynomial (Var m) ℤ :=
  literalNorm M U (varList m (fun i=>MvPolynomial.X (pVar i))
    (fun i=>MvPolynomial.X (qVar i)) odd (MvPolynomial.X (baseVar m)))

theorem eval_hilbertPolynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)
    (hG:M.E=Set.univ)(hU:flat M U)(x:Var m→ℤ):
    MvPolynomial.eval x (hilbertPolynomial M U m odd hG hU)=
    hilbertEval M U m odd hG hU (fun i=>x (pVar i)) (fun i=>x (qVar i)) (x (baseVar m)) := by
  simp [hilbertPolynomial,hilbertEval,gradeMonomial,gradeWeight,map_sum,map_mul,map_pow,map_prod]

theorem eval_normalizedChainPolynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(x:Var m→ℤ):
    MvPolynomial.eval x (normalizedChainPolynomial M U m odd)=
    normEval M U (varList m (fun i=>x (pVar i)) (fun i=>x (qVar i)) odd (x (baseVar m))) := by
  rw [normalizedChainPolynomial,literalNorm_eq_eval,map_evalR (MvPolynomial.eval x),varList_map]
  simp only [MvPolynomial.eval_X,evalR_int]

theorem actual_hilbert_polynomial (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U):
    hilbertPolynomial M U m odd hG hU=normalizedChainPolynomial M U m odd := by
  apply MvPolynomial.funext
  intro x
  rw [eval_hilbertPolynomial,eval_normalizedChainPolynomial,hilbert_eq_normalized]

theorem degree_outside_support_zero (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
    (d:Grade m)(hd:d∉degreeSupport M U m odd):
    finrank ℚ (gradeSubspace M U m odd hG hU d)=0 := by
  rw [grade_dim]
  have hEmpty:IsEmpty {a:State M U m odd//degree M a.val=d} := ⟨fun a=>hd (mem_image.mpr ⟨a.val,mem_univ _,a.property⟩)⟩
  exact Fintype.card_of_isEmpty

theorem even_base_grade_zero (M:Matroid E)(U:Finset E)(m:ℕ)(d:Grade m)
    (hd:d∈degreeSupport M U m false):d.2=0 := by
  obtain ⟨a,_,rfl⟩:=mem_image.mp hd
  change a.val.2.2.card=0
  rw [valid_even M a.property,card_empty]

theorem varList_length {R:Type*}(m:ℕ)(p q:Fin m→R)(odd:Bool)(t:R):
    (varList m p q odd t).length=2*m+(if odd then 1 else 0) := by
  induction m with
  | zero=>cases odd <;> simp [varList]
  | succ m ih=>simp only [varList,List.length_cons,ih];omega

#print axioms actual_hilbert_polynomial
end
end LWWAlgebra
