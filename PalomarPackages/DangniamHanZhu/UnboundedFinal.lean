module
public import UnboundedGraph
public import UnboundedRadicalFast
public import UnboundedObstruction

@[expose] public section
namespace QuantumCover
noncomputable section

theorem unbounded_local_cover_gap_explicit (k:ℕ) (hk:3≤k) :
    ∃ G:SimpleGraph (Site (gapD k)),localCoverNumber G=3 ∧ k<localTwoCoverNumber G := by
  obtain ⟨hd,he,hed,he2,hls,hel,hl2,_⟩:=gap_parameters k
  obtain ⟨O,hO,hR⟩:=exists_slack_radical_good (d:=gapD k) (gapE k) (gapL k) hd he hed he2
    (radical_event_count (gapE k) (gapL k) he hed hl2 hel hls)
  apply full_family_from_test O hk
  intro m hm
  apply no_two_family O (gapE k) (gapL k) k hO hR (gap_parameters_stronger k) m
  intro v x y z
  obtain ⟨a,b,hab⟩:=hm v
  rcases hab x with hx|hx <;> rcases hab y with hy|hy <;> rcases hab z with hz|hz <;>
    simp [hx,hy,hz]

theorem unbounded_local_cover_gap (k:ℕ) :
    ∃ n:ℕ,∃ G:SimpleGraph (Site n),localCoverNumber G=3 ∧ k<localTwoCoverNumber G := by
  obtain ⟨G,h⟩:=unbounded_local_cover_gap_explicit (max 3 k) (le_max_left _ _)
  exact ⟨gapD (max 3 k),G,h.1,lt_of_le_of_lt (le_max_right _ _) h.2⟩
#print axioms unbounded_local_cover_gap_explicit
#print axioms unbounded_local_cover_gap
end
end QuantumCover
