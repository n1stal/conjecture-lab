module
public import CutDominance

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq OA] [DecidableEq OB]

def localCross (W:A→B→OA→OB→ℝ) (i:A) (j:B) (a a':OA) (b b':OB) : ℝ :=
  (W i j a b-W i j a b'-W i j a' b+W i j a' b')/4

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq OA] [DecidableEq OB] in
theorem restricted_cross_local (W:A→B→OA→OB→ℝ) (a a':A→OA) (b b':B→OB) (i:A) (j:B) :
    rCross (restricted W a a' b b') i j = localCross W i j (a i) (a' i) (b j) (b' j) := by
  simp [rCross,fCross,restricted,pick,localCross]

/-- Arbitrary finite-output proper facet without quantum advantage cannot
contain a cut whose attainable maximum coefficient magnitude dominates all
other crossing magnitudes combined. The supplied capacities must bound all
local output contrasts and attain the negative extremum at the distinguished
edge, which always exists for the actual maximum absolute contrast. -/
theorem no_advantage_facet_cut (W:A→B→OA→OB→ℝ) (L:ℝ)
    (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (M:A→B→ℝ) (u:A→ℝ) (v:B→ℝ)
    (hu:∀ i,u i=0∨u i=1) (hv:∀ j,v j=0∨v j=1)
    (hm:∀ i j,0≤M i j)
    (hcap:∀ i j a a' b b',localCross W i j a a' b b'*(u i-v j)^2≤M i j)
    (i:A) (j:B) (hne:0<M i j) (a a':OA) (b b':OB)
    (hneg:localCross W i j a a' b b'*(u i-v j)^2= -M i j) :
    2*M i j<∑ k,∑ l,M k l := by
  obtain ⟨a₀,b₀,h0,ha0,hb0⟩:=facet_event_coverage W L hf i j a b
  obtain ⟨a₁,b₁,h1,ha1,hb1⟩:=facet_event_coverage W L hf i j a' b'
  let T:=restricted W a₀ a₁ b₀ b₁
  have hpsd : ∀ x y,0≤lapQ (rCross T) x y := by
    intro x y
    have h:=no_advantage_pair_tangent W L a₀ a₁ b₀ b₁ h0 h1 hno 1 (by norm_num) x y
    change 0≤tangentQ (rA T) (rB T) (rCross T) 1 x y at h
    rw [lapQ_eq] at h
    exact h
  apply psd_cut_strict_dominance (rCross T) M u v hu hv hpsd hm _ i j hne _
  · intro k l
    unfold cutD
    change rCross (restricted W a₀ a₁ b₀ b₁) k l*(u k-v l)^2≤M k l
    rw [restricted_cross_local]
    exact hcap k l _ _ _ _
  · unfold cutD
    change rCross (restricted W a₀ a₁ b₀ b₁) i j*(u i-v j)^2= -M i j
    rw [restricted_cross_local,ha0,ha1,hb0,hb1]
    exact hneg

#print axioms no_advantage_facet_cut
end
end GillBell
