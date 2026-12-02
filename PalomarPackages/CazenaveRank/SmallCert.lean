module

public import PolyCert
public import Mathlib.Data.List.Sort
@[expose] public section

namespace CazenaveRank.SmallCert
open PolyCert
def sortedLists (D : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | len+1, lo => (List.range (D-lo)).flatMap fun i =>
      (sortedLists D len (lo+i)).map fun l => (lo+i)::l

def weightList (l : List ℕ) : List ℕ := l.map fun d => lower[d+1]!
def score (D : ℕ) (l : List ℕ) : ℕ :=
  let w := weightList l
  2*lower[D]! * w.sum +
    (l.map fun d => lower[d+1]! * (w.reverse.take d).sum).sum
def valid (l : List ℕ) : Bool := (l.count 0 ≤ 1) && (l.sum%2=0)
def ok (D : ℕ) (l : List ℕ) : Bool := !valid l || (score D l ≥ threshold (D+1)*K)

theorem sortedLists_complete (D lo : ℕ) (l : List ℕ)
    (hs : l.Pairwise (·≤·)) (hb : ∀ x∈l,lo≤x ∧ x<D) :
    l ∈ sortedLists D l.length lo := by
  induction l generalizing lo with
  | nil => simp [sortedLists]
  | cons a l ih =>
    have ha := hb a (by simp)
    have hs' := List.pairwise_cons.mp hs
    have hl : ∀ x∈l,a≤x ∧ x<D := by
      intro x hx
      exact ⟨hs'.1 x hx,(hb x (by simp [hx])).2⟩
    have hi := ih a hs'.2 hl
    have hm : a-lo ∈ List.range (D-lo) := List.mem_range.mpr (by omega)
    simp only [List.length_cons,sortedLists,List.mem_flatMap]
    refine ⟨a-lo,hm,?_⟩
    have eq : lo+(a-lo)=a := by omega
    rw [eq]
    apply List.mem_map.mpr
    exact ⟨l,hi,rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small2 : (sortedLists 2 2 0).all (ok 2) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small3 : (sortedLists 3 3 0).all (ok 3) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small4 : (sortedLists 4 4 0).all (ok 4) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small5 : (sortedLists 5 5 0).all (ok 5) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small6 : (sortedLists 6 6 0).all (ok 6) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small7 : (sortedLists 7 7 0).all (ok 7) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small8 : (sortedLists 8 8 0).all (ok 8) = true := by decide
#print axioms small8
end CazenaveRank.SmallCert

