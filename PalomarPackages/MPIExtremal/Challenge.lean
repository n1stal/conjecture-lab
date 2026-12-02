module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter Topology
namespace MPI
universe u
section
variable {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V] [hL : DecidableRel (fun a b : V => a ≤ b)]

def incomp (u v:V):Prop:= ¬u≤v ∧ ¬v≤u
instance decidableIncomp : DecidableRel (incomp (V:=V)) := fun u v=>inferInstanceAs (Decidable (¬u≤v ∧ ¬v≤u))

noncomputable def extensions (S:Finset V):Finset (List V) :=
  S.toList.permutations.toFinset.filter (fun l=>l.Pairwise (fun x y=>¬y≤x))

noncomputable def extensionCount (S:Finset V):ℕ := (extensions S).card

def preds (S:Finset V) (v:V):Finset V:=S.filter (fun u=>u≤v ∧ u≠v)

def succs (S:Finset V) (v:V):Finset V:=S.filter (fun u=>v≤u ∧ u≠v)

/-- Each unordered pair of distinct comparable elements is counted once, by its larger endpoint. -/
def comparableCount (S:Finset V):ℕ := ∑ v∈S,(preds S v).card

end

/-- Number of ordered pairs of members (including equal pairs) lying within
one block of the balanced k-block ordinal sum of n elements. -/
def balancedBudget (n k:ℕ):ℕ :=
  (k-n%k)*(n/k)^2+(n%k)*(n/k+1)^2

/-- Number of linear extensions of the balanced ordinal sum of k antichains
of an n-element ground set. -/
def balancedExtensions (n k:ℕ):ℕ :=
  (n/k).factorial^(k-n%k)*(n/k+1).factorial^(n%k)

/-- Comparable unordered pair count for the balanced antichain ordinal sum. -/
def balancedComparable (n k:ℕ):ℕ :=
  (n^2-balancedBudget n k)/2

/-- Number of comparable pairs in the disjoint union of balanced chains. -/
def balancedChainComparable (n k:ℕ):ℕ := (balancedBudget n k-n)/2

/-- Number of linear extensions of the disjoint union of balanced chains:
interleave the chains, whose internal orders are forced. -/
def balancedChainExtensions (n k:ℕ):ℕ := n.factorial / balancedExtensions n k

noncomputable def rootCount (n m:ℕ):ℝ := Real.exp (Real.log (m:ℝ)/n)

noncomputable def countFor (n:ℕ) (P:PartialOrder (Fin n)):ℕ :=
  @extensionCount (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b)) univ

noncomputable def compFor (n:ℕ) (P:PartialOrder (Fin n)):ℕ :=
  @comparableCount (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b)) univ

/-- Exact finite minimum in the source at density 1/k: all partial orders
on the standard n-element ground set satisfying k*(2*comp)≤n*(n−1). -/
def countSet (n k:ℕ):Set ℕ :=
  { e | ∃ P : PartialOrder (Fin n),
      k*(2*compFor n P)≤n*(n-1) ∧ e=countFor n P }

noncomputable def fminus (n k:ℕ):ℕ := sInf (countSet n k)

/-- Exact finite conjecture 12(b) of McDiarmid, Penman and Iliopoulos.
Each finite partial order with at least as many comparable pairs as the
balanced ordinal sum of k antichains has at most as many linear extensions. -/
theorem conjecture_12_b_exact {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:balancedComparable S.card k≤comparableCount S) :
    extensionCount S≤balancedExtensions S.card k := by
  sorry

/-- The exact lower extremal conjecture, 13(b). -/
theorem conjecture_13_b_exact {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:comparableCount S≤balancedChainComparable S.card k) :
    balancedChainExtensions S.card k≤extensionCount S := by
  sorry

/-- Literal asymptotic conjecture 13(a), with minimum over all partial orders on Fin n. -/
theorem conjecture_13_a_exact (k:ℕ) (hk:2≤k) :
    Tendsto (fun n:ℕ=>rootCount n (fminus n k)) atTop (𝓝 (k:ℝ)) := by
  sorry

end MPI
