module
public import ESWeakP6Link

@[expose] public section
namespace ErdosSos1986
open Finset

/-- The explicit balanced 3+3, 18-edge, K5-free three-uniform host. -/
def mixedTripleSix : Finset (Finset (Fin 6)) :=
  ((univ:Finset (Fin 6)).powersetCard 3).filter
    (fun E=>0<(E∩({0,1,2}:Finset (Fin 6))).card ∧ (E∩({0,1,2}:Finset (Fin 6))).card<3)

lemma mixedTripleSix_card : mixedTripleSix.card=18:=by decide

lemma mixedTripleSix_uniform : Uniform 3 mixedTripleSix:=by
  intro E hE
  exact (mem_powersetCard.mp (mem_filter.mp hE).1).2

lemma mixedTripleSix_cliqueFree : HyperCliqueFree 3 5 mixedTripleSix:=by
  change ∀ P:Finset (Fin 6),P.card=5→∃ E:Finset (Fin 6),E⊆P∧E.card=3∧E∉mixedTripleSix
  decide

/-- Already at rank three, six vertices, the proposed extremal
identification in the authors' printed Problem 6 is false. -/
theorem problem6_proposed_identification_false :
    ∃ B:Finset (Finset (Fin 6)),Uniform 3 B∧HyperCliqueFree 3 5 B∧
      ∀ C:Finset (Finset (Fin 6)),Uniform 3 C→WeakBaseline 3 C→C.card<B.card:=by
  refine ⟨mixedTripleSix,mixedTripleSix_uniform,mixedTripleSix_cliqueFree,?_⟩
  intro C hU hC
  have hh:=baseline_global_link_bound (n:=6) (r:=3) (by decide) hU hC
  change 9*C.card≤150 at hh
  rw [mixedTripleSix_card]
  omega

end ErdosSos1986
#print axioms ErdosSos1986.problem6_proposed_identification_false
