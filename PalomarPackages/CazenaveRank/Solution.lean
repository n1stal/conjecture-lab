module

public import RankBound
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph Matrix
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cazenave (arXiv:2611.03879v1), Conjecture 6(iv), rank inequality:
for every connected finite simple graph on at least two vertices. -/
theorem cazenave_conjecture_6_iv_rank (hconn : G.Connected) (hn : 2≤Fintype.card V) :
    (3/2:ℝ)*Real.sqrt ((adjacency G).rank:ℝ)+1-(3/2:ℝ)*Real.sqrt 2≤
    ∑ e∈G.edgeFinset,edgeWeight G e := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v : V,0<G.degree v := by
    intro v
    exact (G.degree_pos_iff_exists_adj v).2 (hconn.preconnected.exists_adj_of_nontrivial v)
  exact rank_bound_edge G hpos hn

end CazenaveRank
#print axioms CazenaveRank.cazenave_conjecture_6_iv_rank
