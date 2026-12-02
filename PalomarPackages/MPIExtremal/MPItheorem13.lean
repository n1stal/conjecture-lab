module
public import MPIlowerFinal
public import MPInormalize
@[expose] public section
open Finset
namespace MPI

theorem conjecture_13_b {V:Type*} [PartialOrder V] [DecidableEq V]
    [DecidableRel ((·≤·):V→V→Prop)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:comparableCount S≤balancedChainComparable S.card k) :
    balancedChainExtensions S.card k≤extensionCount S :=
  conjecture_13b_of_normalize normalize_exists S k hk hcomp

#print axioms conjecture_13_b
end MPI
