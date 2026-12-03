module
public import FacetCut

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq OA] [DecidableEq OB]

/-- For a negative attained edge, positivity of the physical tangent
Laplacian bounds its squared difference by half the full graph energy.
This works with arbitrary real potentials, not just cuts. -/
theorem no_advantage_facet_leverage (W:A→B→OA→OB→ℝ) (L:ℝ)
    (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (M:A→B→ℝ)
    (hcap:∀ i j a a' b b',localCross W i j a a' b b'≤M i j)
    (i:A) (j:B) (a a':OA) (b b':OB)
    (hneg:localCross W i j a a' b b'= -M i j)
    (u:A→ℝ) (v:B→ℝ) :
    2*M i j*(u i-v j)^2≤lapQ M u v := by
  obtain ⟨a₀,b₀,h0,ha0,hb0⟩:=facet_event_coverage W L hf i j a b
  obtain ⟨a₁,b₁,h1,ha1,hb1⟩:=facet_event_coverage W L hf i j a' b'
  let T:=restricted W a₀ a₁ b₀ b₁
  have h:=no_advantage_pair_tangent W L a₀ a₁ b₀ b₁ h0 h1 hno 1 (by norm_num) u v
  change 0≤tangentQ (rA T) (rB T) (rCross T) 1 u v at h
  rw [lapQ_eq] at h
  let E:A×B→ℝ:=fun p=>(M p.1 p.2-rCross T p.1 p.2)*(u p.1-v p.2)^2
  have hE (p:A×B):0≤E p := by
    apply mul_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    change rCross (restricted W a₀ a₁ b₀ b₁) p.1 p.2≤M p.1 p.2
    rw [restricted_cross_local]
    exact hcap _ _ _ _ _ _
  have hei:E (i,j)=2*M i j*(u i-v j)^2 := by
    unfold E
    change (M i j-rCross (restricted W a₀ a₁ b₀ b₁) i j)*(u i-v j)^2=_
    rw [restricted_cross_local,ha0,ha1,hb0,hb1,hneg]
    ring
  have hsum:∑ p:A×B,E p=lapQ M u v-lapQ (rCross T) u v := by
    simp [E,Fintype.sum_prod_type,sub_mul,Finset.sum_sub_distrib,lapQ]
  have hh := Finset.single_le_sum (f:=E) (fun p _=>hE p) (Finset.mem_univ (i,j))
  rw [hei,hsum] at hh
  linarith

#print axioms no_advantage_facet_leverage

end
end GillBell
