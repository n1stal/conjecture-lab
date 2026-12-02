module
public import MizziCDC
@[expose] public section
namespace Mizzi
open SimpleGraph Equiv

theorem mizzi_cousins_conjecture {V W : Type*} [hFinite : Finite V] (G : SimpleGraph V) (H : SimpleGraph W)
    (hconn : G.Connected) (hnb : NonBipartite G)
    (h : OrdinaryIso (CDC G) (CDC H)) (hno : ¬ OrdinaryIso G H) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧
      ((HasTwo G.Adj k ∧ HasCycle H.Adj (2*k)) ∨
      (HasTwo H.Adj k ∧ HasCycle G.Adj (2*k))) :=
  mizzi_cousins_core G H hconn hnb h hno

theorem mizzi_unstable_conjecture {V : Type*} [hFinite : Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnb : NonBipartite G) (ha : Asymmetric G)
    (hu : CDCUnstable G) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2*k) :=
  mizzi_unstable_core G hconn hnb ha hu

#print axioms mizzi_cousins_conjecture
#print axioms mizzi_unstable_conjecture
end Mizzi
