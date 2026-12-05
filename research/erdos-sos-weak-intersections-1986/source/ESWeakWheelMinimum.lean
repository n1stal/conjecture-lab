module
public import ESWeakThreeColor
public import ESWeakNineColor

@[expose] public section
namespace ErdosSos1986

/-- No graph of at most nine edges without a four-clique can beat
the quarter-cube bound. This includes arbitrary finite ambient grounds. -/
theorem problem1_requires_ten_edges {α:Type*} [Fintype α] [DecidableEq α]
    {B F:Finset (Finset α)} (hU:Uniform 2 B) (hK:GraphK4Free B)
    (hF:WeakOK B F) (hlarge:2^(Fintype.card α-2)<F.card) :
    10≤B.card := by
  by_contra he
  have hC:=nine_edge_colorable B hU hK (by omega)
  exact (not_lt_of_ge (three_color_weak_bound hU hC hF)) hlarge

/-- The exact minimum example in the last part of Problem 1: ten edges
and chromatic number four. The same example also has six vertices. -/
theorem problem1_minimum_edges_ten :
    (∀ n (B F:Finset (Finset (Fin n))), Uniform 2 B→GraphK4Free B→
      WeakOK B F→2^(n-2)<F.card→10≤B.card∧¬GraphColorable 3 B) ∧
    ∃ B F:Finset (Finset (Fin 6)),Uniform 2 B∧GraphK4Free B∧
      B.card=10∧GraphColorable 4 B∧¬GraphColorable 3 B∧WeakOK B F∧16<F.card := by
  constructor
  · intro n B F hU hK hF hlarge
    have hbig:2^(Fintype.card (Fin n)-2)<F.card:=by simpa only [Fintype.card_fin] using hlarge
    refine ⟨problem1_requires_ten_edges hU hK hF hbig,?_⟩
    intro hC
    exact (not_lt_of_ge (three_color_weak_bound hU hC hF)) hbig
  · obtain ⟨B,F,hU,hE,hK,hC4,hC3,hF,h17⟩:=problem1_wheel_six
    exact ⟨B,F,hU,hK,hE,hC4,hC3,hF,by omega⟩

end ErdosSos1986
#print axioms ErdosSos1986.problem1_requires_ten_edges
#print axioms ErdosSos1986.problem1_minimum_edges_ten
