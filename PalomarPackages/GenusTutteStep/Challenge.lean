module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace GenusTutteStep
open Finset Matroid MvPolynomial
noncomputable section

abbrev Pair (k:ℕ) := {p : Fin k × Fin k // p.1<p.2}
abbrev Test (k:ℕ) := Fin k ⊕ (Pair k × Bool)
abbrev Tuple (E:Type*) (k:ℕ) := Fin k→Finset E

def testBool {k:ℕ} (x:Fin k→Bool) (t:Test k) : Bool :=
  Sum.elim x (fun q=>if q.2 then x q.1.val.1 || x q.1.val.2 else x q.1.val.1 && x q.1.val.2) t

def testSet {E:Type*} [_hE:DecidableEq E] {k:ℕ} (A:Tuple E k) (t:Test k) : Finset E :=
  Sum.elim A (fun q=>if q.2 then A q.1.val.1∪A q.1.val.2 else A q.1.val.1∩A q.1.val.2) t

def sizeProfile {E:Type*} [_hE:DecidableEq E] {k:ℕ} (A:Tuple E k) : Test k→ℕ :=
  fun t=>(testSet A t).card

def rankN {E:Type*} (M:Matroid E) (S:Finset E) : ℕ := (M.eRk (S:Set E)).toNat

def genusProfile {E:Type*} [_hE:DecidableEq E] (M:Matroid E) {k:ℕ} (A:Tuple E k) : Test k→ℕ×ℕ :=
  fun t=>((testSet A t).card,rankN M (testSet A t))

def profileCount {E:Type*} [_hE:Fintype E] [_hD:DecidableEq E] (M:Matroid E) (k:ℕ) (s:Test k→ℕ×ℕ) : ℕ :=
  Nat.card {A:Tuple E k // genusProfile M A=s}

def genusTutte {E:Type*} [_hE:Fintype E] [_hD:DecidableEq E] (M:Matroid E) (k:ℕ) : MvPolynomial (Test k × Bool) ℤ :=
  ∑ A:Tuple E k,∏ t:Test k,
    (X (t,false)-1)^(M.eRank.toNat-rankN M (testSet A t)) *
    (X (t,true)-1)^((testSet A t).card-rankN M (testSet A t))


open Classical
section
variable {E:Type*} [_hF:Fintype E][_hD:DecidableEq E]

def coreElements (M:Matroid E):Finset E :=
  univ.filter (fun e=>M.IsNonloop e ∧ ¬M.IsColoop e)

def classOf (M:Matroid E)(e:E):Finset E :=
  (coreElements M).filter (fun f=>M.closure {f}=M.closure {e})

def coreClasses (M:Matroid E):Finset (Finset E) :=
  (coreElements M).image (classOf M)

def baseCount (M:Matroid E):ℕ := Nat.card {B:Finset E // M.IsBase (B:Set E)}

end

def reconGenus (m:ℕ) : ℕ := m+4+Nat.log2 m.factorial


theorem miezaki_conjecture_5_12 (g K:ℕ)(hg:0<g) :
    ∃ n:ℕ,K≤n∧∃ M M':Matroid (Fin n),
      M.E=Set.univ∧M'.E=Set.univ∧
      genusTutte M g=genusTutte M' g∧
      genusTutte M (g+1)≠genusTutte M' (g+1) := by
  sorry

theorem reconstruction_genus_bound {E E':Type*} [_hF:Fintype E] [_hD:DecidableEq E] [_hF':Fintype E'] [_hD':DecidableEq E']
    (M:Matroid E)(N:Matroid E')(hM:M.E=Set.univ)(hN:N.E=Set.univ)
    (he:genusTutte M (reconGenus (min (coreClasses M).card (coreClasses M✶).card))=
       genusTutte N (reconGenus (min (coreClasses M).card (coreClasses M✶).card))) :
    ∃ e:E≃E',M.mapEquiv e=N := by
  sorry

theorem miezaki_reconstruction_quantitative {n:ℕ}(M:Matroid (Fin n))(hM:M.E=Set.univ):
    ∃ g:ℕ,0<g∧g≤4*(Nat.sqrt (baseCount M)+1)*(Nat.log2 (baseCount M+1)+5)∧
      ∀ n':ℕ,∀ N:Matroid (Fin n'),N.E=Set.univ→genusTutte M g=genusTutte N g→
        ∃ e:Fin n≃Fin n',M.mapEquiv e=N := by
  sorry

theorem miezaki_problem_5_8 :
    ∀ ε:ℝ,0<ε→∃ B:ℕ,∀ n:ℕ,∀ M:Matroid (Fin n),M.E=Set.univ→B≤baseCount M→
      ∃ g:ℕ,0<g∧(g:ℝ)≤ε*baseCount M∧
        ∀ n':ℕ,∀ N:Matroid (Fin n'),N.E=Set.univ→genusTutte M g=genusTutte N g→
          ∃ e:Fin n≃Fin n',M.mapEquiv e=N := by
  sorry

end
end GenusTutteStep
