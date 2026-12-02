module

public import CBLFinal
public import CBLFidelity

@[expose] public section

namespace CBL

/-- A counterexample to Conjecture 1 at k=0. -/
theorem conjecture_1_false :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ¬∃ N:ℕ, ∀ n≥N, rhoZero A (n+1)<rhoZero A n :=
  castano_bernard_luca_false

/-- Stronger: strict failures of non-strict log-concavity at arbitrarily large indices. -/
theorem infinitely_many_logconvex_indices :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ∀ N:ℕ, ∃ n:ℕ, N+1≤n ∧
        restrictedCount A (n-1)*restrictedCount A (n+1)>(restrictedCount A n)^2 :=
  by
    obtain ⟨A,h1,hpos,hP,hLC⟩:=infinite_counterexample extension_logconvex
    refine ⟨A,h1,hpos,fun j=>allProperties_P hP (j+1),?_⟩
    intro N
    by_contra! h
    apply hLC
    exact ⟨N,fun n hn=>h n hn⟩
#print axioms conjecture_1_false
#print axioms infinitely_many_logconvex_indices
end CBL
