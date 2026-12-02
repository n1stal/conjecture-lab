module

public import Classification
public import OddLabelled
public import Profiles
public import Witnesses

@[expose] public section
namespace Borda.Draft
variable {n m : Nat} (D : Borda.Draft n m)

private theorem tests_of_universal (h : D.Universal) (hm : n < m) (hm5 : 5 ≤ m) : D.Tests :=
  { live := D.nonempty_of_universal h hm,
    small := fun _ _ => D.singleton_forbids_triple h hm5,
    solo := fun _ _ _ _ => D.earlier_singleton h,
    pair := fun _ _ _ _ _ => D.earlier_pair h }

/-- Anholcer–Bartkowiak–Bosek–Grytczuk, Conj. 4.4: even maximal drafts. -/
theorem even_classification (hn : 3 ≤ n) (hm : m = 2*n) :
    D.ProfilesUniversal ↔ D.EvenShape := by
  rw [D.profiles_iff]
  refine ⟨fun h => D.classify_even (D.tests_of_universal h (by omega) (by omega)) hm, ?_⟩
  intro h; apply D.sufficient
  intro i
  obtain ⟨p,q,hb,hp,hq,hs⟩ := h i
  exact Or.inr ⟨p,q,hb,by omega,hs⟩

/-- Anholcer–Bartkowiak–Bosek–Grytczuk, Conj. 4.4: odd maximal drafts. -/
theorem odd_classification (hn : 3 ≤ n) (hm : m+1 = 2*n) :
    D.ProfilesUniversal ↔ D.OddShape := by
  rw [D.profiles_iff]
  refine ⟨fun h => D.classify_odd (D.tests_of_universal h (by omega) (by omega)) hn hm, ?_⟩
  intro h; apply D.sufficient
  intro i
  rcases h.2 i with hs | ⟨p,q,hb,_,hp,hq,hs⟩
  · exact Or.inl hs
  · exact Or.inr ⟨p,q,hb,by omega,hs.le⟩

/-- The two clauses together, for every number of agents and every draft. -/
theorem conjecture_4_4 (hn : 3 ≤ n) :
    (m = 2*n → (D.ProfilesUniversal ↔ D.EvenShape)) ∧
    (m+1 = 2*n → (D.ProfilesUniversal ↔ D.OddShape)) :=
  ⟨D.even_classification hn,D.odd_classification hn⟩

#print axioms conjecture_4_4
/-- Exact number of labelled universal fixed-order drafts for each maximal length,
with universality quantified over sincere Borda profiles. -/
theorem conjecture_4_4_counts {n : Nat} (hn : 3 ≤ n) :
    Nat.card {D : Borda.Draft n (2*n) // D.ProfilesUniversal} = n.factorial * 2^(n-1) ∧
    Nat.card {D : Borda.Draft n (2*n-1) // D.ProfilesUniversal} = n.factorial := by
  constructor
  · rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun D : Borda.Draft n (2*n) => D.even_classification hn rfl))]
    cases n with
    | zero => omega
    | succ k => simpa only [Nat.succ_sub_one] using Borda.evenShape_count k
  · rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun D : Borda.Draft n (2*n-1) => D.odd_classification hn (by omega)))]
    exact Borda.oddShape_count (by omega)

#print axioms conjecture_4_4_counts

end Borda.Draft
