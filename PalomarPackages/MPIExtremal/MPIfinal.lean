module
public import MPIcompare
@[expose] public section
open Finset
namespace MPI
universe u

/-- Comparable unordered pair count for the balanced antichain ordinal sum. -/
def balancedComparable (n k:ℕ):ℕ :=
  (n^2-balancedBudget n k)/2

lemma square_parity (x:ℕ) : ∃ t:ℕ,x^2=x+2*t := by
  induction x with
  | zero=>exact ⟨0,by simp⟩
  | succ x ih =>
    obtain ⟨t,ht⟩:=ih
    exact ⟨t+x,by nlinarith⟩

lemma balancedBudget_parity (n k:ℕ) (hk:0<k) : ∃ t:ℕ,balancedBudget n k=n+2*t := by
  let q:=n/k
  let r:=n%k
  let a:=k-r
  obtain ⟨x,hx⟩:=square_parity q
  obtain ⟨y,hy⟩:=square_parity (q+1)
  have hr:r≤k:=Nat.le_of_lt (Nat.mod_lt _ hk)
  have hn:n=k*q+r:=by simpa [q,r,Nat.add_comm] using (Nat.mod_add_div n k).symm
  have hna:n=a*q+r*(q+1):=by
    dsimp [a]
    rw [hn,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
  refine ⟨a*x+r*y,?_⟩
  change a*q^2+r*(q+1)^2=n+2*(a*x+r*y)
  rw [hx,hy,Nat.mul_add,Nat.mul_add,hna]
  ring

theorem balancedComparable_iff (n k c:ℕ) (hk:0<k) :
    balancedComparable n k≤c ↔ n^2≤balancedBudget n k+2*c := by
  obtain ⟨x,hx⟩:=square_parity n
  obtain ⟨y,hy⟩:=balancedBudget_parity n k hk
  unfold balancedComparable
  omega

/-- Exact finite conjecture 12(b) of McDiarmid, Penman and Iliopoulos.
Each finite partial order with at least as many comparable pairs as the
balanced ordinal sum of k antichains has at most as many linear extensions. -/
theorem conjecture_12_b {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:balancedComparable S.card k≤comparableCount S) :
    extensionCount S≤balancedExtensions S.card k :=
  conjecture_12b S k hk ((balancedComparable_iff _ _ _ (by omega)).mp hcomp)

#print axioms conjecture_12_b
end MPI
