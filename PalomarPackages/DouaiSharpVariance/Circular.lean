module
public import SortedFan
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace DouaiRankTwo

/-- Strict open positively oriented circular interval, allowing
wrap-around at 4. Unlike Arc, the interval may be longer than a half-turn. -/
def CircularBetween (s t z : ℝ) : Prop :=
  (s<t ∧ s<z ∧ z<t) ∨ (t<s ∧ (s<z ∨ z<t))

noncomputable def prevKey (theta k : ℝ) : ℝ := if k<theta then k else k-4
noncomputable def nextKey (theta k : ℝ) : ℝ := if theta<k then k else k+4

theorem circular_endpoints {s t theta : ℝ}
    (h : CircularBetween s t theta) : theta≠s ∧ theta≠t := by
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2|h2⟩ <;> constructor <;> intro he <;> linarith

/-- For a ray not in the interior of a sector containing theta, its
unwrapped predecessor key is at most the sector's first endpoint. -/
theorem pred_bound {s t theta k : ℝ}
    (hs : 0≤s ∧ s<4) (ht : 0≤t ∧ t<4) (hk : 0≤k ∧ k<4)
    (hb : CircularBetween s t theta) (hn : ¬ CircularBetween s t k)
    (_hneq : k≠theta) :
    prevKey theta k ≤ prevKey theta s := by
  have hn' : ¬(s<t ∧ s<k ∧ k<t) ∧ ¬(t<s ∧ (s<k ∨ k<t)) := not_or.mp hn
  have hnot := hn'.1
  have hnot' := hn'.2
  push Not at hnot hnot'
  rcases hb with ⟨hst,hstheta,hthetat⟩|⟨hts,hstheta|htheta⟩ <;>
    unfold prevKey <;> split
  all_goals try split
  all_goals
    by_contra! hbad
    first
      | linarith
      | have h1 := hnot (by linarith) (by linarith); linarith
      | have h1 := (hnot' (by linarith)).1; have h2 := (hnot' (by linarith)).2; linarith

/-- The corresponding successor bound. -/
theorem succ_bound {s t theta k : ℝ}
    (hs : 0≤s ∧ s<4) (ht : 0≤t ∧ t<4) (hk : 0≤k ∧ k<4)
    (hb : CircularBetween s t theta) (hn : ¬ CircularBetween s t k)
    (_hneq : k≠theta) :
    nextKey theta t ≤ nextKey theta k := by
  have hn' : ¬(s<t ∧ s<k ∧ k<t) ∧ ¬(t<s ∧ (s<k ∨ k<t)) := not_or.mp hn
  have hnot := hn'.1
  have hnot' := hn'.2
  push Not at hnot hnot'
  rcases hb with ⟨hst,hstheta,hthetat⟩|⟨hts,hstheta|htheta⟩ <;>
    unfold nextKey <;> split
  all_goals split
  all_goals
    by_contra! hbad
    first
      | linarith
      | have h1 := hnot (by linarith) (by linarith); linarith
      | have h1 := (hnot' (by linarith)).1; have h2 := (hnot' (by linarith)).2; linarith

theorem prev_injective {theta s t : ℝ}
    (hs : 0≤s ∧ s<4) (ht : 0≤t ∧ t<4)
    (he : prevKey theta s=prevKey theta t) : s=t := by
  unfold prevKey at he
  split at he <;> split at he <;> linarith

theorem next_injective {theta s t : ℝ}
    (hs : 0≤s ∧ s<4) (ht : 0≤t ∧ t<4)
    (he : nextKey theta s=nextKey theta t) : s=t := by
  unfold nextKey at he
  split at he <;> split at he <;> linarith

#print axioms pred_bound
#print axioms succ_bound
end DouaiRankTwo


