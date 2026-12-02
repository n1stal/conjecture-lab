module
public import FamilyWeight
public import FamilyPlanar
@[expose] public section
namespace FractionalForest

/-- A finite bipartite planar graph lies arbitrarily close to fractional arboricity two. -/
theorem bipartite_planar_near_two (ε:ℝ)(hε:0<ε) :
    ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V, StraightLinePlanar G ∧
      (∃ c : V→Bool, ∀ a b, G.Adj a b → c a ≠ c b) ∧
      2-ε<sourceFractionalVertexArboricity G ∧
      sourceFractionalVertexArboricity G≤2 := by
  obtain ⟨d,hd⟩ := exists_depth_near_two ε hε
  refine ⟨TreeVertex (d+1) d,inferInstance,treeGraph (d+1) d,
    treeGraph_planar (d+1) d (by omega),⟨treeColor,fun _ _ h=>tree_color_adj h⟩,?_,
    tree_source_upper (d+1) d⟩
  exact lt_of_lt_of_le hd (tree_source_lower (by omega) (by omega))

/-- Negative answer to the source's follow-up question on a uniform 2−ε bound. -/
theorem triangle_free_planar_no_uniform_gap (ε:ℝ)(hε:0<ε) :
    ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V, StraightLinePlanar G ∧
      (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧
      2-ε<sourceFractionalVertexArboricity G := by
  obtain ⟨V,hV,G,hP,⟨c,hc⟩,hgt,_⟩:=bipartite_planar_near_two ε hε
  refine ⟨V,hV,G,hP,?_,hgt⟩
  intro a b d ha hb hd
  have h1:=hc a b ha
  have h2:=hc b d hb
  have h3:=hc d a hd
  cases haC:c a <;> cases hbC:c b <;> cases hdC:c d <;> simp_all

def bipartitePlanarArboricityValues : Set ℝ :=
  {x | ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V, StraightLinePlanar G ∧
     (∃ c : V→Bool, ∀ a b, G.Adj a b→c a≠c b) ∧
     x=sourceFractionalVertexArboricity G}

/-- The exact sharp universal supremum for bipartite planar finite simple graphs. -/
theorem bipartite_planar_arboricity_supremum_two :
    sSup bipartitePlanarArboricityValues=2 := by
  have hbound:∀x∈bipartitePlanarArboricityValues,x≤2 := by
    intro x hx
    obtain ⟨V,hV,G,hP,⟨c,hc⟩,rfl⟩:=hx
    exact bipartite_source_upper G c (fun h=>hc _ _ h)
  have hbdd:BddAbove bipartitePlanarArboricityValues:=⟨2,hbound⟩
  have hne:bipartitePlanarArboricityValues.Nonempty := by
    obtain ⟨V,hV,G,hP,hc,hgt,hupper⟩:=bipartite_planar_near_two 1 (by norm_num)
    exact ⟨sourceFractionalVertexArboricity G,V,hV,G,hP,hc,rfl⟩
  apply le_antisymm (csSup_le hne hbound)
  by_contra! ht
  have heps:0<2-sSup bipartitePlanarArboricityValues := by linarith
  obtain ⟨V,hV,G,hP,hc,hgt,hupper⟩:=bipartite_planar_near_two _ heps
  have hx:sourceFractionalVertexArboricity G∈bipartitePlanarArboricityValues :=
    ⟨V,hV,G,hP,hc,rfl⟩
  have hle:=le_csSup hbdd hx
  linarith

end FractionalForest
#print axioms FractionalForest.triangle_free_planar_no_uniform_gap
#print axioms FractionalForest.bipartite_planar_arboricity_supremum_two
