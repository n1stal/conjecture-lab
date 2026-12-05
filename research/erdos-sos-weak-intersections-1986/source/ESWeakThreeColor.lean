module
public import ESWeakFourWheel
public import ESWeakCosets
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

private def colorColumn (c:Fin 3) (i:Fin 2):ZMod 2 :=
  if c.val=0 then if i.val=0 then 1 else 0
  else if c.val=1 then if i.val=0 then 0 else 1
  else 1

private lemma colorColumn_pair_combo :
    ∀ a b:Fin 3,a≠b→∀x y:ZMod 2,
      x • colorColumn a + y • colorColumn b=0→x=0∧y=0 := by
  decide

/-- Any actual proper 3-colouring assigns an independent pair of
binary columns to every actual edge. -/
theorem three_color_representable {α:Type*} [DecidableEq α]
    {B:Finset (Finset α)} (hU:Uniform 2 B) (hC:GraphColorable 3 B) :
    Representable 2 B := by
  classical
  obtain ⟨c,hc⟩:=hC
  refine ⟨fun a=>colorColumn (c a),?_⟩
  intro E hE
  let e : Fin 2 ≃ E := (Finset.equivFinOfCardEq (hU E hE)).symm
  let u:E:=e 0
  let v:E:=e 1
  have huv:u.val≠v.val := by
    intro he
    have he' : e 0=e 1 := Subtype.ext he
    exact (by decide:(0:Fin 2)≠1) (e.injective he')
  have hp:E={u.val,v.val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact u.property
      · exact v.property
    · rw [hU E hE,card_pair_eq_two_iff.mpr huv]
  have hcv:c u.val≠c v.val := hc _ _ huv (hp ▸ hE)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  have hh := e.sum_comp (fun t:E=>g t • colorColumn (c t.val))
  rw [hg] at hh
  have heq:g u • colorColumn (c u.val)+g v • colorColumn (c v.val)=0 := by
    simpa only [Fin.sum_univ_two,u,v] using hh
  obtain ⟨hu,hv⟩:=colorColumn_pair_combo _ _ hcv _ _ heq
  have hcases : e.symm a=0∨e.symm a=1 := (by decide:∀ i:Fin 2,i=0∨i=1) _
  rcases hcases with h|h
  · have ha:a=u:=by rw [←e.apply_symm_apply a,h]
    simpa only [ha] using hu
  · have ha:a=v:=by rw [←e.apply_symm_apply a,h]
    simpa only [ha] using hv

/-- The literal weak cube bound for any 3-colourable graph
(without importing graph-theoretic stand-ins). -/
theorem three_color_weak_bound {α:Type*} [Fintype α] [DecidableEq α]
    {B F:Finset (Finset α)} (hU:Uniform 2 B) (hC:GraphColorable 3 B)
    (hF:WeakOK B F) : F.card≤2^(Fintype.card α-2) := by
  classical
  by_cases hB:B.Nonempty
  · exact representable_weak_bound hB hU (three_color_representable hU hC) hF
  · have hcard:F.card≤1 := by
      apply card_le_one.mpr
      intro S hS T hT
      by_contra h
      obtain ⟨E,hE,_⟩:=hF S hS T hT h
      exact hB ⟨E,hE⟩
    exact hcard.trans (Nat.one_le_pow _ _ (by decide))

end ErdosSos1986
#print axioms ErdosSos1986.three_color_representable
#print axioms ErdosSos1986.three_color_weak_bound
