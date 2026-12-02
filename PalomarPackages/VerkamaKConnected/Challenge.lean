module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
open scoped BigOperators
noncomputable section

def valueGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := (a<b ∧ π.symm b<π.symm a) ∨ (b<a ∧ π.symm a<π.symm b)
  symm := ⟨by intro a b; tauto⟩
  loopless := ⟨by intro a; simp⟩

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : DecidableRel (valueGraph π).Adj :=
  fun a b => inferInstanceAs (Decidable ((a<b ∧ π.symm b<π.symm a) ∨ (b<a ∧ π.symm a<π.symm b)))

def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ a : Fin n, ∑ b : Fin n, if a<b ∧ π.symm b<π.symm a then 1 else 0

def KConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k<n ∧ ∀ S : Finset (Fin n), S.card<k → (G.induce ((S : Set (Fin n))ᶜ)).Connected

end
end VerkamaOptimal

namespace VerkamaKConnected
open VerkamaOptimal

theorem result (n k : ℕ) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n))
    (hconn : KConnected (valueGraph π) k) : (k+1)*n ≤ 2*invCount π+2*k := by
  sorry

theorem sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ π : Equiv.Perm (Fin (2*k)), KConnected (valueGraph π) k ∧ invCount π=k*k := by
  sorry

end VerkamaKConnected
