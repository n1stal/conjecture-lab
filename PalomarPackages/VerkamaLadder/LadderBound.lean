module

public import LadderPersistence

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

/-- The positive deficit relative to the sharp coefficient for forbidden
ladders of k+2 rungs. -/
def ladderDeficit {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℤ :=
  (3 * (k : ℤ) + 4) * S.card - (2 * (k : ℤ) + 2) * inversions π S

def LadderBudget {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ladderDeficit k π S ≤ 4 * (k : ℤ) + 6 ∨
  (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      ladderDeficit k π S ≤ 3 * (k : ℤ) + 6 + 2 * (r : ℤ) ∧
      Nonempty (TerminalChain π S (r+1))) ∨
  (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      ladderDeficit k π S ≤ 4 * (k : ℤ) + 6 + 2 * (r : ℤ) ∧
      Nonempty (FreshChain π S r))

private theorem deficit_singleton {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) :
    ladderDeficit k π (insert x S) =
      ladderDeficit k π S + (3*(k:ℤ)+4) -
        (2*(k:ℤ)+2) * ((neighbours π S x).card : ℤ) := by
  rw [ladderDeficit,ladderDeficit,Finset.card_insert_of_notMem hx,inversions_insert π S x hx]
  push_cast
  ring

private theorem deficit_double {n : ℕ} (k : ℕ) {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (e : Double π S) :
    ladderDeficit k π (insert e.u (insert e.v S)) = ladderDeficit k π S + 2 := by
  have huv : e.u ≠ e.v := ne_of_lt (e.hux.trans e.hxv)
  rw [ladderDeficit,ladderDeficit,Finset.card_insert_of_notMem (by simp [huv,e.hu]),
    Finset.card_insert_of_notMem e.hv,e.inversion_increment]
  push_cast
  ring

private theorem fresh_below_target {n : ℕ} {k r : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (t : FreshChain π S r) (hr : r ≤ k+1)
    (havoid : ¬ HasLadder π (k+2)) : r ≤ k := by
  by_contra h
  have eq : r = k+1 := by omega
  have hL := t.toTerminal.hasLadder
  rw [eq] at hL
  exact havoid hL

theorem ladder_budget {n : ℕ} {k : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (run : EarRun π S) (hk : 1 ≤ k)
    (havoid : ¬ HasLadder π (k+2)) : LadderBudget k π S := by
  induction run with
  | triangle a b c hab hbc hba hcb =>
    obtain ⟨hc,he⟩ := triangle_counts π a b c hab hbc hba hcb
    left
    simp [ladderDeficit,hc,he]
    omega
  | square a b c d hab hbc hcd hcv hda hav =>
    obtain ⟨hc,he⟩ := square_counts π a b c d hab hbc hcd hcv hda hav
    right; right
    refine ⟨1,by omega,hk,?_,⟨initialSquareChain π a b c d hab hbc hcd hcv hda hav⟩⟩
    simp [ladderDeficit,hc,he]
    omega
  | @singleton S run x hx hdegree ih =>
    have heq := deficit_singleton k π S x hx
    have hdec : ladderDeficit k π (insert x S) ≤ ladderDeficit k π S - (k:ℤ) := by
      have hd : 0 ≤ ((neighbours π S x).card : ℤ) - 2 := by omega
      have hk' : 0 ≤ 2*(k:ℤ)+2 := by omega
      nlinarith [mul_nonneg hk' hd]
    rcases ih with h | ⟨r,hr,hk',h,ht⟩ | ⟨r,hr,hk',h,hf⟩
    · left; omega
    · left; omega
    · by_cases htwo : (neighbours π S x).card = 2
      · right; left
        exact ⟨r,hr,hk',by omega,hf.elim (fun t => t.singleton x hx htwo)⟩
      · left
        have hd : 0 ≤ ((neighbours π S x).card : ℤ) - 3 := by omega
        have hnon : 0 ≤ 2*(k:ℤ)+2 := by omega
        have hbig : ladderDeficit k π (insert x S) ≤
            ladderDeficit k π S - (3*(k:ℤ)+2) := by
          nlinarith [mul_nonneg hnon hd]
        omega
  | @double S run e ih =>
    have heq := deficit_double k e
    rcases ih with h | ⟨r,hr,hk',h,⟨t⟩⟩ | ⟨r,hr,hk',h,⟨t⟩⟩
    · right; right
      exact ⟨1,by omega,hk,by omega,⟨e.initialChain⟩⟩
    · right; right
      let t' := t.extend e
      exact ⟨r+1,by omega,fresh_below_target t' (by omega) havoid,by omega,⟨t'⟩⟩
    · right; right
      let t' := t.toTerminal.extend e
      exact ⟨r+1,by omega,fresh_below_target t' (by omega) havoid,by omega,⟨t'⟩⟩

/-- Sharp universal lower bound for the exact inversion count. Forbidding the
ladder permutation obtained from 21 by k+1 northeast double extensions
forces the coefficient (3k+4)/(2k+2). -/
theorem general_ladder_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (havoid : ¬ HasLadder π (k+2))
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (3*k+4)*n ≤ (2*k+2)*inversions π Finset.univ + 6*k+6 := by
  have h := ladder_budget (complete_run π hn hc hd) hk havoid
  have hb : ladderDeficit k π Finset.univ ≤ 6*(k:ℤ)+6 := by
    rcases h with h | ⟨r,hr,hk',h,_⟩ | ⟨r,hr,hk',h,_⟩ <;> omega
  unfold ladderDeficit at hb
  simp only [Finset.card_univ,Fintype.card_fin] at hb
  have h' : (3*(k:ℤ)+4)*(n:ℤ) ≤
      (2*(k:ℤ)+2)*(inversions π Finset.univ : ℤ) + 6*(k:ℤ)+6 := by linarith
  exact_mod_cast h'

#print axioms general_ladder_bound

end D5.S3.Combinatorics.Permutation.Verkama62Local
