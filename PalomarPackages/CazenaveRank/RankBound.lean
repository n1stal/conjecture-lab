module

public import Large
public import FiniteCoverOrder
public import LowRank
public import EdgeEquality

@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rank part of Cazenave's Conjecture 6(iv). This stronger theorem
    needs only no isolated vertices, rather than connectedness. -/
theorem rank_bound (hpos : ∀ v : V,0<G.degree v) (hn : 2≤Fintype.card V) :
    (3/2:ℝ)*Real.sqrt ((adjacency G).rank:ℝ)+1-(3/2:ℝ)*Real.sqrt 2≤randic G := by
  classical
  let r := (adjacency G).rank
  have hnr : r≤Fintype.card V := (adjacency G).rank_le_card_height
  by_cases hr : r≤2
  · exact low_rank_bound G hpos hn r hr
  by_cases hbig : 55≤Fintype.card V
  · have H := largeOrder G hpos hbig
    have hs : (1:ℝ)≤Real.sqrt 2 := by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [H,hs]
  have hn3 : 3≤Fintype.card V := by omega
  have hn54 : Fintype.card V≤54 := by omega
  obtain ⟨S,hS,σ,hσ⟩ := rank_cover_matrix (adjacency G) (adjacency_hermitian G)
  have hσ' : ∀ v:S,G.Adj v.val (σ v).val := by
    intro v
    have hv := hσ v
    unfold adjacency at hv
    by_contra hn
    rw [G.adj_comm] at hn
    simp [hn] at hv
  have H := finiteCoverOrder G hpos hn3 hn54 r (by omega) hnr S hS σ hσ'
  change (3/2:ℝ)*Real.sqrt (r:ℝ)+1-(3/2:ℝ)*Real.sqrt 2≤randic G
  linarith only [H]

/-- The edge-set form, counting each unordered edge once. -/
theorem rank_bound_edge (hpos : ∀ v : V,0<G.degree v) (hn : 2≤Fintype.card V) :
    (3/2:ℝ)*Real.sqrt ((adjacency G).rank:ℝ)+1-(3/2:ℝ)*Real.sqrt 2≤
     ∑ e∈G.edgeFinset, edgeWeight G e := by
  rw [←randic_eq_edge_sum]
  exact rank_bound G hpos hn

end CazenaveRank
#print axioms CazenaveRank.rank_bound
#print axioms CazenaveRank.rank_bound_edge
