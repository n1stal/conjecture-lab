module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.Nodup

@[expose] public section

open Finset
namespace CBL

/-- Count partitions into the explicitly listed positive weights and unlimited
copies of 1. For a list of distinct weights at least 2, this is exactly the
ordinary restricted partition count for that set together with 1. -/
def part (W : List ℕ) (n : ℤ) : ℤ :=
  List.rec (motive := fun _list : List ℕ => ℤ → ℤ)
    (fun z => if z<0 then 0 else 1)
    (fun a _tail f z =>
      if z<0 then 0 else ∑ j∈range (z.toNat/a+1), f (z-(a:ℤ)*j)) W n

noncomputable def boundedWeights (A:Set ℕ) (n:ℕ) : List ℕ :=
  by
    classical
    exact (List.range (n+1)).reverse.filter (fun a=>decide (2≤a ∧ a∈A))

/-- Restricted partitions into positive parts in A, for 1∈A. The nontrivial
parts are enumerated in decreasing order, and copies of 1 are implicit. -/
noncomputable def restrictedCount (A:Set ℕ) (n:ℕ) : ℤ := part (boundedWeights A n) n

/-- Bateman–Erdős P_j: more than j allowed parts remain in the original set,
and the gcd after deleting any j distinct members is 1. -/
def PropertyP (A:Set ℕ) (j:ℕ) : Prop :=
  (∃ T:Finset ℕ, (↑T:Set ℕ)⊆A ∧ T.card=j+1) ∧
  ∀ S:Finset ℕ, (↑S:Set ℕ)⊆A → S.card=j →
    ∀ d:ℕ, (∀ a∈A,a∉S → d∣a) → d=1

/-- Exact ratio for k=0 in Castaño-Bernard–Luca Conjecture 1, using p(-1)=0. -/
noncomputable def rhoZero (A:Set ℕ) (n:ℕ) : ℚ :=
  let p : ℚ := restrictedCount A n
  let prev : ℚ := if n=0 then 0 else restrictedCount A (n-1)
  (p-prev)/p

/-- A counterexample to Conjecture 1 at k=0. -/
theorem conjecture_1_false :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ¬∃ N:ℕ, ∀ n≥N, rhoZero A (n+1)<rhoZero A n :=
  sorry

/-- Stronger: strict failures of non-strict log-concavity at arbitrarily large indices. -/
theorem infinitely_many_logconvex_indices :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ∀ N:ℕ, ∃ n:ℕ, N+1≤n ∧
        restrictedCount A (n-1)*restrictedCount A (n+1)>(restrictedCount A n)^2 :=
  sorry
end CBL
