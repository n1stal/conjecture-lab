module

public import LadderGraph

@[expose] public section

set_option autoImplicit false
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

/-- Conventional rung and rail adjacency of P_r □ K₂. -/
def standardLadderAdj (i j : ℕ) (b c : Bool) : Prop :=
  (i = j ∧ b ≠ c) ∨ ((i+1 = j ∨ j+1 = i) ∧ b = c)

def railName (i : ℕ) (b : Bool) : Bool :=
  if i % 2 = 0 then b else !b

theorem rail_involution (i : ℕ) (b : Bool) :
    railName i (railName i b) = b := by
  unfold railName
  split <;> simp_all

theorem rail_adj (i j : ℕ) (b c : Bool) :
    ladderAdj i j (railName i b) (railName j c) ↔ standardLadderAdj i j b c := by
  by_cases h : i = j
  · subst j
    unfold ladderAdj standardLadderAdj railName
    split <;> cases b <;> cases c <;> simp
  · by_cases h₁ : i+1=j
    · have hpar : (i % 2 = 0) ↔ ¬(j % 2 = 0) := by omega
      unfold ladderAdj standardLadderAdj railName
      by_cases hpar' : i%2=0 <;> cases b <;> cases c <;> simp_all <;> omega
    · by_cases h₂ : j+1=i
      · have hpar : (i % 2 = 0) ↔ ¬(j % 2 = 0) := by omega
        unfold ladderAdj standardLadderAdj railName
        by_cases hpar' : i%2=0 <;> cases b <;> cases c <;> simp_all <;> omega
      · unfold ladderAdj standardLadderAdj
        omega

def HasCartesianLadder {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin r × Bool ↪ Fin n, ∀ a b,
    (valueGraph π).Adj (f a) (f b) ↔ standardLadderAdj a.1.val b.1.val a.2 b.2

theorem HasInducedLadder.cartesian {n : ℕ} {π : Equiv.Perm (Fin n)} {r : ℕ}
    (h : HasInducedLadder π r) : HasCartesianLadder π r := by
  obtain ⟨f,hf⟩ := h
  let e : Fin r × Bool ↪ Fin r × Bool :=
    { toFun := fun a => (a.1, railName a.1.val a.2)
      inj' := by
        intro a b he
        change (a.1, railName a.1.val a.2) = (b.1, railName b.1.val b.2) at he
        have hp := congrArg (fun p : Fin r × Bool => p.1) he
        have h₁ : a.1 = b.1 := hp
        have h₂ : railName a.1.val a.2 = railName a.1.val b.2 := by
          have := congrArg Prod.snd he
          change railName a.1.val a.2 = railName b.1.val b.2 at this
          rw [← h₁] at this
          exact this
        have h₃ := congrArg (railName a.1.val) h₂
        rw [rail_involution,rail_involution] at h₃
        exact Prod.ext h₁ h₃ }
  refine ⟨e.trans f,?_⟩
  intro a b
  exact (hf (e a) (e b)).trans (rail_adj _ _ _ _)

/-- General sharp coefficient for all forbidden ordinary ladder graphs. -/
theorem general_cartesian_ladder_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (havoid : ¬ HasCartesianLadder π (k+2))
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (3*k+4)*n ≤ (2*k+2)*inversions π Finset.univ + 6*k+6 :=
  general_induced_ladder_bound k hk π hn (fun h => havoid h.cartesian) hc hd

#print axioms general_cartesian_ladder_bound

end D5.S3.Combinatorics.Permutation.Verkama62Local
