module
public import ES1976GapDominance

@[expose] public section
noncomputable section
namespace ErdosSimonovits1976
open Finset Function Filter SimpleGraph
open scoped BigOperators Classical Topology SimpleGraph

/-- Exactly one incident edge at each right vertex, with all left vertices
also covered when the right part is at least as large. -/
def starEdges (t q : ℕ) : Finset (Fin t × Fin q) :=
  Finset.univ.filter (fun ij => ij.2.val % t = ij.1.val)

theorem starEdges_card {t q : ℕ} (ht : 0 < t) :
    (starEdges t q).card = q := by
  classical
  let e : Fin q ↪ Fin t × Fin q :=
    ⟨fun j => (⟨j.val % t, Nat.mod_lt _ ht⟩,j),
      fun _ _ h => congrArg Prod.snd h⟩
  have he : starEdges t q = Finset.univ.map e := by
    ext ij
    constructor
    · intro hij
      have hmod := (Finset.mem_filter.mp hij).2
      refine Finset.mem_map.mpr ⟨ij.2, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext hmod) rfl
    · intro hij
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hij
      rw [← hj]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem star_noIsolated {t q : ℕ} (ht : 0 < t) (hq : t ≤ q) :
    NoIsolated (crossGraph (starEdges t q)) := by
  intro v
  cases v with
  | inl i =>
    let j : Fin q := ⟨i.val,i.isLt.trans_le hq⟩
    refine ⟨Sum.inr j, ?_⟩
    apply (crossGraph_adj_inl_inr _ _ _).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.mod_eq_of_lt i.isLt⟩
  | inr j =>
    let i : Fin t := ⟨j.val % t,Nat.mod_lt _ ht⟩
    refine ⟨Sum.inl i, ?_⟩
    apply (crossGraph_adj_inr_inl _ _ _).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

theorem sum_edge_card {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph U) (H : SimpleGraph V) :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  classical
  have hd : Disjoint (G.map (Sum.inl : U → U ⊕ V)).edgeSet
      (H.map (Sum.inr : V → U ⊕ V)).edgeSet := by
    rw [SimpleGraph.disjoint_edgeSet,SimpleGraph.map_inl,
      SimpleGraph.map_inr,disjoint_iff_inf_le]
    intro u v h
    cases u <;> cases v
    · simpa using h.2
    · simpa using h.1
    · simpa using h.1
    · simpa using h.1
  have hG := SimpleGraph.card_edgeFinset_map (Function.Embedding.inl : U ↪ U ⊕ V) G
  have hH := SimpleGraph.card_edgeFinset_map (Function.Embedding.inr : V ↪ U ⊕ V) H
  simp only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hG hH ⊢
  change (G.map (Sum.inl : U → U ⊕ V)).edgeSet.ncard = G.edgeSet.ncard at hG
  change (H.map (Sum.inr : V → U ⊕ V)).edgeSet.ncard = H.edgeSet.ncard at hH
  rw [← SimpleGraph.map_inl_sup_map_inr,SimpleGraph.edgeSet_sup,
    Set.ncard_union_eq hd,hG,hH]

theorem sum_noIsolated {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (hG : NoIsolated G) (hH : NoIsolated H) : NoIsolated (G ⊕g H) := by
  intro v
  cases v with
  | inl u =>
    obtain ⟨w,hw⟩ := hG u
    exact ⟨Sum.inl w,hw⟩
  | inr u =>
    obtain ⟨w,hw⟩ := hH u
    exact ⟨Sum.inr w,hw⟩

theorem map_noIsolated {U V : Type*} (G : SimpleGraph U) (e : U ≃ V)
    (hG : NoIsolated G) : NoIsolated (G.map e) := by
  intro v
  obtain ⟨w,hw⟩ := hG (e.symm v)
  refine ⟨e w, ?_⟩
  have ha := (SimpleGraph.Iso.map e G).map_adj_iff.mpr hw
  simpa using ha

/-- Vertex set of the two graphs before relabelling to Fin k. -/
abbrev GapVertices (k : ℕ) :=
  ((Fin (2*(k/6)) ⊕ Fin (2*(k/6))) ⊕ (Fin (k/6) ⊕ Fin (k/6+k%6)))

theorem gapVertices_card (k : ℕ) : Fintype.card (GapVertices k) = k := by
  simp only [GapVertices,Fintype.card_sum,Fintype.card_fin]
  have h := Nat.div_add_mod k 6
  omega

def gapLowerGraph (k : ℕ) : SimpleGraph (GapVertices k) :=
  KB (2*(k/6)) (2*(k/6)) ⊕g crossGraph (starEdges (k/6) (k/6+k%6))

def gapUpperGraph (k : ℕ) : SimpleGraph (GapVertices k) :=
  KB (2*(k/6)) (2*(k/6)) ⊕g KB (k/6) (k/6+k%6)

theorem gapGraphs_nested (k : ℕ) : gapLowerGraph k ≤ gapUpperGraph k := by
  intro u v huv
  cases u <;> cases v
  · exact huv
  · exact huv
  · exact huv
  · exact crossGraph_le_KB _ huv

theorem gapUpper_bipartite (k : ℕ) : (gapUpperGraph k).IsBipartite := by
  unfold gapUpperGraph
  apply SimpleGraph.colorable_sum.mpr
  exact ⟨SimpleGraph.IsBipartite.completeBipartiteGraph _ _,
    SimpleGraph.IsBipartite.completeBipartiteGraph _ _⟩

theorem gapLower_noIsolated {k : ℕ} (hk : 12 ≤ k) : NoIsolated (gapLowerGraph k) := by
  unfold gapLowerGraph
  exact sum_noIsolated (KB_noIsolated (by omega) (by omega))
    (star_noIsolated (by omega) (by omega))

theorem gapUpper_noIsolated {k : ℕ} (hk : 12 ≤ k) : NoIsolated (gapUpperGraph k) := by
  intro v
  obtain ⟨w,hw⟩ := gapLower_noIsolated hk v
  exact ⟨w,gapGraphs_nested k hw⟩

theorem gapGraphs_eventual_equiv {k : ℕ} (hk : 12 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      SimpleGraph.extremalNumber n (gapLowerGraph k) =
        SimpleGraph.extremalNumber n (gapUpperGraph k) := by
  have ht : 2 ≤ k/6 := by omega
  have hq : k/6 ≤ k/6+k%6 := by omega
  have hC : KB (2*(k/6)) (2*(k/6)) ⊑ gapLowerGraph k :=
    ⟨(SimpleGraph.Embedding.sumInl :
      KB (2*(k/6)) (2*(k/6)) ↪g gapLowerGraph k).toCopy⟩
  filter_upwards [eventual_union_equiv (k/6) (k/6+k%6) ht hq] with n hn
  change SimpleGraph.extremalNumber n (gapUpperGraph k) =
    SimpleGraph.extremalNumber n (KB (2*(k/6)) (2*(k/6))) at hn
  exact le_antisymm (SimpleGraph.IsContained.of_le (gapGraphs_nested k)).extremalNumber_le
    (hn.symm ▸ hC.extremalNumber_le)

theorem gapGraphs_exact_edge_gap {k : ℕ} (hk : 12 ≤ k) :
    (gapUpperGraph k).edgeFinset.card - (gapLowerGraph k).edgeFinset.card =
      (k/6-1)*(k/6+k%6) := by
  have ht : 0 < k/6 := by omega
  let C := KB (2*(k/6)) (2*(k/6))
  let H := KB (k/6) (k/6+k%6)
  let L := crossGraph (starEdges (k/6) (k/6+k%6))
  have hU := sum_edge_card C H
  have hL := sum_edge_card C L
  have hH := KB_edge_card (k/6) (k/6+k%6)
  have hE := crossGraph_edge_card (starEdges (k/6) (k/6+k%6))
  simp only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hU hL hH hE ⊢
  change (C ⊕g H).edgeSet.ncard - (C ⊕g L).edgeSet.ncard =
    (k/6-1)*(k/6+k%6)
  change H.edgeSet.ncard = (k/6)*(k/6+k%6) at hH
  change L.edgeSet.ncard = (starEdges (k/6) (k/6+k%6)).card at hE
  rw [hU,hL,Nat.add_sub_add_left,hH,hE,starEdges_card ht,Nat.sub_mul,one_mul]

theorem gapGraphs_quadratic_edge_gap {k : ℕ} (hk : 12 ≤ k) :
    k^2 ≤ 288*((gapUpperGraph k).edgeFinset.card-(gapLowerGraph k).edgeFinset.card) := by
  rw [gapGraphs_exact_edge_gap hk]
  let t := k/6
  let q := k/6+k%6
  change k^2 ≤ 288*((t-1)*q)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hq : t ≤ q := by dsimp [q,t]; omega
  have hk12 : k ≤ 12*t := by
    dsimp [t] at ht ⊢
    have h := Nat.div_add_mod k 6
    have hr := Nat.mod_lt k (by decide : 0 < 6)
    omega
  have ht2 : t ≤ 2*(t-1) := by omega
  calc
    k^2 = k*k := by ring
    _ ≤ (12*t)*(12*t) := Nat.mul_le_mul hk12 hk12
    _ = 144*(t*t) := by ring
    _ ≤ 144*((2*(t-1))*q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ht2 hq)
    _ = 288*((t-1)*q) := by ring

/-- The exact eventual extremal numbers of the actual forbidden graphs are
equal, even though their edge counts differ quadratically. All graphs have
exactly k vertices, are bipartite, and have no isolated vertices. Every
k ≥ 12 is attained. -/
theorem erdos_simonovits1976_nested_quadratic_gap (k : ℕ) (hk : 12 ≤ k) :
    ∃ G₁ G₂ : SimpleGraph (Fin k),
      G₁ ≤ G₂ ∧ G₁.IsBipartite ∧ G₂.IsBipartite ∧
      NoIsolated G₁ ∧ NoIsolated G₂ ∧
      (∀ᶠ n : ℕ in atTop, SimpleGraph.extremalNumber n G₁ =
        SimpleGraph.extremalNumber n G₂) ∧
      k^2 ≤ 288*(G₂.edgeFinset.card-G₁.edgeFinset.card) := by
  classical
  let e : GapVertices k ≃ Fin k := Fintype.equivFinOfCardEq (gapVertices_card k)
  let G₁ := (gapLowerGraph k).map e
  let G₂ := (gapUpperGraph k).map e
  let i₁ : gapLowerGraph k ≃g G₁ := SimpleGraph.Iso.map e _
  let i₂ : gapUpperGraph k ≃g G₂ := SimpleGraph.Iso.map e _
  have hle : G₁ ≤ G₂ := SimpleGraph.map_monotone e (gapGraphs_nested k)
  have h₂ := (gapUpper_bipartite k).of_hom i₂.symm.toHom
  have h₁ := SimpleGraph.Colorable.mono_left hle h₂
  refine ⟨G₁,G₂,hle,h₁,h₂,map_noIsolated _ e (gapLower_noIsolated hk),
    map_noIsolated _ e (gapUpper_noIsolated hk),?_,?_⟩
  · filter_upwards [gapGraphs_eventual_equiv hk] with n hn
    calc
      SimpleGraph.extremalNumber n G₁ = SimpleGraph.extremalNumber n (gapLowerGraph k) :=
        SimpleGraph.extremalNumber_congr_right i₁.symm
      _ = SimpleGraph.extremalNumber n (gapUpperGraph k) := hn
      _ = SimpleGraph.extremalNumber n G₂ := SimpleGraph.extremalNumber_congr_right i₂
  · have hc₁ := i₁.card_edgeFinset_eq
    have hc₂ := i₂.card_edgeFinset_eq
    have hgap := gapGraphs_quadratic_edge_gap hk
    simp only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hc₁ hc₂ hgap ⊢
    rw [← hc₁,← hc₂]
    exact hgap

/-- The universal upper bound establishing sharp quadratic order. -/
theorem bipartite_nested_gap_upper (k : ℕ) (G₁ G₂ : SimpleGraph (Fin k))
    (h₂ : G₂.IsBipartite) :
    4*(G₂.edgeFinset.card-G₁.edgeFinset.card) ≤ k^2 := by
  classical
  have h := h₂.four_mul_encard_edgeSet_le
  rw [← Set.coe_fintypeCard,SimpleGraph.card_edgeSet,
    ENat.card_eq_coe_natCard,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  have hc : 4*G₂.edgeFinset.card ≤ k^2 := by exact_mod_cast h
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hc

/-- In particular, no universal linear edge-gap bound can hold in the
historical nested-equivalent setting. -/
theorem erdos_simonovits1976_no_linear_gap (B : ℕ) :
    ∃ k : ℕ, ∃ G₁ G₂ : SimpleGraph (Fin k),
      G₁ ≤ G₂ ∧ G₁.IsBipartite ∧ G₂.IsBipartite ∧
      NoIsolated G₁ ∧ NoIsolated G₂ ∧
      (∀ᶠ n : ℕ in atTop, SimpleGraph.extremalNumber n G₁ =
        SimpleGraph.extremalNumber n G₂) ∧
      B*k < G₂.edgeFinset.card-G₁.edgeFinset.card := by
  let k := 288*B+12
  have hk : 12 ≤ k := by omega
  obtain ⟨G₁,G₂,hle,h₁,h₂,hi₁,hi₂,he,hg⟩ :=
    erdos_simonovits1976_nested_quadratic_gap k hk
  refine ⟨k,G₁,G₂,hle,h₁,h₂,hi₁,hi₂,he,?_⟩
  by_contra h
  have hle' : G₂.edgeFinset.card-G₁.edgeFinset.card ≤ B*k := le_of_not_gt h
  have hh := hg.trans (Nat.mul_le_mul_left 288 hle')
  have hkk : 288*B < k := by omega
  have hpos : 0 < k := by omega
  have hstrict : (288*B)*k < k^2 := by
    simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hkk hpos
  rw [← Nat.mul_assoc] at hh
  exact (not_lt_of_ge hh) hstrict

#print axioms erdos_simonovits1976_nested_quadratic_gap
#print axioms bipartite_nested_gap_upper
#print axioms erdos_simonovits1976_no_linear_gap

end ErdosSimonovits1976
