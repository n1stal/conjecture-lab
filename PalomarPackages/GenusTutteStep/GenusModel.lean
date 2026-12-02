module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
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

theorem mem_testSet {E:Type*} [_hE:DecidableEq E] {k:ℕ} (A:Tuple E k) (t:Test k)(e:E) :
    e∈testSet A t ↔ testBool (fun i=>decide (e∈A i)) t=true := by
  rcases t with i|⟨p,b⟩
  · simp [testSet,testBool]
  · cases b <;> simp [testSet,testBool]

end
end GenusTutteStep
