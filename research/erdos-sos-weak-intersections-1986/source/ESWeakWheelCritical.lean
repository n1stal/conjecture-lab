module
public import ESWeakThreeColor
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def puncturedWheelColors (E:Finset (Fin 6)) : Fin 6 → Fin 3 :=
  if E={0,1} then ![0,0,1,2,1,2] else
  if E={0,2} then ![0,1,0,2,1,2] else
  if E={0,3} then ![0,1,2,0,1,2] else
  if E={0,4} then ![0,1,2,1,0,2] else
  if E={0,5} then ![0,1,2,1,2,0] else
  if E={1,2} then ![0,1,1,2,1,2] else
  if E={2,3} then ![0,1,2,2,1,2] else
  if E={3,4} then ![0,1,2,1,1,2] else
  if E={4,5} then ![0,1,2,1,2,2] else
  ![0,1,2,1,2,1]
private def chordQuad (E:Finset (Fin 6)) : Finset (Fin 6) :=
  if E={1,3} then {0,1,2,3} else
  if E={1,4} then {0,1,4,5} else
  if E={2,4} then {0,2,3,4} else
  if E={2,5} then {0,1,2,5} else {0,3,4,5}
private def chordFamily (E:Finset (Fin 6)) : Finset (Finset (Fin 6)) :=
  univ.filter (fun S:Finset (Fin 6)=>3≤(S∩chordQuad E).card)
private theorem puncturedColor_check : ∀ E∈wheel5Edges,∀ u v:Fin 6,
    u≠v → {u,v}∈wheel5Edges.erase E → puncturedWheelColors E u≠puncturedWheelColors E v := by
  decide
private theorem chord_check : ∀ E:Finset (Fin 6),E.card=2→E∉wheel5Edges→
    (chordQuad E).card=4 ∧ (chordFamily E).card=20 ∧
    ∀u∈chordQuad E,∀v∈chordQuad E,u≠v→{u,v}∈insert E wheel5Edges := by
  decide

/-- Literal addition/deletion criticality, on this six-vertex ground.
No classification of all critical graphs. -/
theorem problem4_bicritical_pentagonal_wheel :
    (WeakOK wheel5Edges wheel5Witness ∧ wheel5Witness.card=17 ∧
      ∀F:Finset (Finset (Fin 6)), WeakOK wheel5Edges F→F.card≤17) ∧
    (∀E∈wheel5Edges,∀F:Finset (Finset (Fin 6)), WeakOK (wheel5Edges.erase E) F→F.card<17) ∧
    (∀E:Finset (Fin 6), E.card=2→E∉wheel5Edges→∃ F:Finset (Finset (Fin 6)),
      WeakOK (insert E wheel5Edges) F ∧ F.card=20) := by
  refine ⟨problem1_pentagonal_wheel_exact,?_,?_⟩
  · intro E hE F hF
    have hu:Uniform 2 (wheel5Edges.erase E) := by
      have hAll:Uniform 2 wheel5Edges := by unfold Uniform; decide
      intro A hA
      exact hAll A (mem_of_mem_erase hA)
    have hC:GraphColorable 3 (wheel5Edges.erase E) :=
      ⟨puncturedWheelColors E,puncturedColor_check E hE⟩
    have h:=three_color_weak_bound hu hC hF
    have hh:F.card≤16:=by simpa using h
    omega
  · intro E hE hN
    obtain ⟨hQ,hsize,hComplete⟩:=chord_check E hE hN
    refine ⟨chordFamily E,?_,hsize⟩
    intro S hS T hT _
    have hs:3≤(S∩chordQuad E).card:=(mem_filter.mp hS).2
    have ht:3≤(T∩chordQuad E).card:=(mem_filter.mp hT).2
    let A:=S∩chordQuad E
    let B:=T∩chordQuad E
    have hu:A∪B⊆chordQuad E := by
      intro x hx
      rcases mem_union.mp hx with hx|hx <;> exact (mem_inter.mp hx).2
    have hcap:=card_le_card hu
    have hline:=card_union_add_card_inter A B
    change 3≤A.card at hs
    change 3≤B.card at ht
    have hi:1<(A∩B).card := by omega
    obtain ⟨u,hu,v,hv,hn⟩:=one_lt_card.mp hi
    have hA:= mem_inter.mp ((mem_inter.mp hu).1)
    have hB:= mem_inter.mp ((mem_inter.mp hu).2)
    have hA':= mem_inter.mp ((mem_inter.mp hv).1)
    have hB':= mem_inter.mp ((mem_inter.mp hv).2)
    exact ⟨{u,v},hComplete u hA.2 v hA'.2 hn,
      by
        intro z hz
        rcases mem_insert.mp hz with he|he
        · subst z; exact mem_inter.mpr ⟨hA.1,hB.1⟩
        · have hzv:z=v:=mem_singleton.mp he
          subst z; exact mem_inter.mpr ⟨hA'.1,hB'.1⟩⟩
end ErdosSos1986
#print axioms ErdosSos1986.problem4_bicritical_pentagonal_wheel
