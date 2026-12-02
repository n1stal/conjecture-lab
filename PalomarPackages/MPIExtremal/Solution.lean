module
public import MPItheorem13
public import MPIasymptoticFinal
@[expose] public section
open Finset Filter Topology
namespace MPI
universe u
/-- Exact finite conjecture 12(b) of McDiarmid, Penman and Iliopoulos.
Each finite partial order with at least as many comparable pairs as the
balanced ordinal sum of k antichains has at most as many linear extensions. -/
theorem conjecture_12_b_exact {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:balancedComparable S.card k≤comparableCount S) :
    extensionCount S≤balancedExtensions S.card k :=
  conjecture_12_b S k hk hcomp
#print axioms conjecture_12_b_exact
/-- The exact lower extremal conjecture, 13(b). -/
theorem conjecture_13_b_exact {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:comparableCount S≤balancedChainComparable S.card k) :
    balancedChainExtensions S.card k≤extensionCount S :=
  conjecture_13_b S k hk hcomp

/-- Literal asymptotic conjecture 13(a), with minimum over all partial orders on Fin n. -/
theorem conjecture_13_a_exact (k:ℕ) (hk:2≤k) :
    Tendsto (fun n:ℕ=>rootCount n (fminus n k)) atTop (𝓝 (k:ℝ)) :=
  conjecture_13_a k hk

#print axioms conjecture_13_b_exact
#print axioms conjecture_13_a_exact
end MPI
