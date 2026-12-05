module
public import ESWeakSmall
public import ESWeakCosets
public import ESWeakSixWitness

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- For every ground and every positive uniformity (indeed also rank
zero), at most five prescribed edges never improve the fixed-edge
kernel bound. No assumptions beyond literal weak intersection. -/
theorem weak_intersections_at_most_five {n r:ℕ} {B F:Finset (Finset (Fin n))}
    (hU:Uniform r B) (hB:B.card≤5) (hF:WeakOK B F) :
    F.card≤2^(n-r) := by
  classical
  by_cases hne:B.Nonempty
  · obtain ⟨E,hE⟩:=hne
    have hr:r≤Fintype.card (Fin n) := by
      rw [←hU E hE]
      exact Finset.card_le_univ E
    have hR:=representable_at_most_five r B hr hB (fun S hS=>(hU S hS).le)
    simpa only [Fintype.card_fin] using representable_weak_bound ⟨E,hE⟩ hU hR hF
  · have hcard:F.card≤1 := by
      apply Finset.card_le_one.mpr
      intro S hS T hT
      by_contra h
      obtain ⟨E,hE,_⟩:=hF S hS T hT h
      exact hne ⟨E,hE⟩
    exact hcard.trans (Nat.one_le_pow _ _ (by decide))

/-- Every r-uniform hypergraph beating the fixed-edge bound
has at least six distinct edges, on every finite ground. -/
theorem weak_intersections_requires_six {n r:ℕ} {B F:Finset (Finset (Fin n))}
    (hU:Uniform r B) (hF:WeakOK B F) (hbig:2^(n-r)<F.card) : 6≤B.card := by
  by_contra h
  exact (not_lt_of_ge (weak_intersections_at_most_five hU (by omega) hF)) hbig

/-- Literal Erdős--Sós 1986 Problem 5, on every ground large enough
for the extremal example: the minimum number of prescribed r-edges
needed to exceed the kernel bound is exactly six, for every r≥2. -/
theorem weak_intersection_minimum_edges_six (r n:ℕ) (hr:2≤r) (hn:r+2≤n) :
    (∀ B F:Finset (Finset (Fin n)),Uniform r B→WeakOK B F→2^(n-r)<F.card→6≤B.card) ∧
    ∃ B F:Finset (Finset (Fin n)),Uniform r B ∧ B.card=6 ∧ WeakOK B F ∧ 2^(n-r)<F.card := by
  refine ⟨?_,six_edges_witness r n hr hn⟩
  intro B F hU hF hbig
  exact weak_intersections_requires_six hU hF hbig

/-- For uniformity one no number of permitted singletons can beat
the usual half-cube intersecting-family bound. -/
theorem weak_intersections_singletons {n:ℕ} {B F:Finset (Finset (Fin n))}
    (hU:Uniform 1 B) (hF:WeakOK B F) : F.card≤2^(n-1) := by
  classical
  by_cases hne:B.Nonempty
  · have hR:Representable 1 B := by
      refine ⟨fun _ _=>1,?_⟩
      intro E hE
      apply Fintype.linearIndependent_iff.mpr
      intro g hg e
      have hu:(univ:Finset E)={e} := by
        symm
        apply Finset.eq_of_subset_of_card_le (by simp)
        simp [Fintype.card_coe,hU E hE]
      have he:=congrArg (fun z : Fin 1→ZMod 2=>z 0) hg
      simpa [hu,Finset.sum_apply,Pi.smul_apply] using he
    simpa only [Fintype.card_fin] using representable_weak_bound hne hU hR hF
  · have hb:B.card≤5 := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact weak_intersections_at_most_five hU hb hF

end ErdosSos1986
#print axioms ErdosSos1986.weak_intersection_minimum_edges_six
#print axioms ErdosSos1986.weak_intersections_requires_six
#print axioms ErdosSos1986.weak_intersections_singletons
