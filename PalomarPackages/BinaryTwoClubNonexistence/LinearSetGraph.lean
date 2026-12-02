module
public import GeneralSolution
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
theorem linear_set_graph_form (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:finrank (ZMod 2) U=n)(hc:Fintype.card K=2^n) :
    ∃ (e0:(K×K)≃ₗ[K](K×K)) (f:K→ₗ[ZMod 2] K),
      ∀ p:K×K,p∈U.map (e0.restrictScalars (ZMod 2)).toLinearMap ↔ p.2=f p.1 := by
  obtain ⟨t,ht⟩ := missing_line n U hu hc
  let e0:=chart t
  let eF:=e0.restrictScalars (ZMod 2)
  let W:=U.map eF.toLinearMap
  have hW:finrank (ZMod 2) W=n:=((eF.submoduleMap U).finrank_eq).symm.trans hu
  have hvert:∀p∈W,p.1=0→p=0:=by
    intro p hp h0
    obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hp
    have hv0:v=0:=ht v hv ((chart_fst_zero t v).mp h0)
    rw [hv0,map_zero]
  let π : W→ₗ[ZMod 2] K := (LinearMap.fst (ZMod 2) K K).comp W.subtype
  have hi : Function.Injective π := by
    intro p q he
    apply Subtype.ext
    have hz : p.val-q.val=0:=hvert (p.val-q.val) (W.sub_mem p.property q.property) (by
      change p.val.1-q.val.1=0
      exact sub_eq_zero.mpr he)
    exact sub_eq_zero.mp hz
  let _ := Fintype.ofFinite W
  have hcard : Fintype.card W=Fintype.card K := by
    rw [←Nat.card_eq_fintype_card,club_card,hW,hc]
  have hs : Function.Surjective π := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard)).mp hi
  let e:W≃ₗ[ZMod 2]K := LinearEquiv.ofBijective π ⟨hi,hs⟩
  let f : K→ₗ[ZMod 2] K := ((LinearMap.snd (ZMod 2) K K).comp W.subtype).comp e.symm.toLinearMap
  refine ⟨e0,f,?_⟩
  intro p
  constructor
  · intro hp
    have he : e ⟨p,hp⟩=p.1 := rfl
    change p.2=(e.symm p.1).val.2
    rw [←he,e.symm_apply_apply]
  · intro hp
    have he : (e.symm p.1).val.1=p.1:=e.apply_symm_apply p.1
    have h : (e.symm p.1).val=p := Prod.ext he hp.symm
    rw [←h]
    exact (e.symm p.1).property

end
end BinaryTwoClub
