module
public import ClubGraph
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [hField:Field K] [hFinite:Fintype K] [hChar:CharP K 2] [hAlg:Algebra (ZMod 2) K]

theorem club_map_invariant_general (e:(K×K)≃ₗ[K](K×K))(k n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsClub k n U) : IsClub k n (U.map ((e.restrictScalars (ZMod 2)).toLinearMap)) := by
  let eF:=e.restrictScalars (ZMod 2)
  change IsClub k n (U.map eF.toLinearMap)
  obtain ⟨hU,P,hP,hI,hother⟩:=hu
  refine ⟨((eF.submoduleMap U).finrank_eq).symm.trans hU,
    P.map e.toLinearMap,((e.submoduleMap P).finrank_eq).symm.trans hP,?_,?_⟩
  · have heq:(P.map e.toLinearMap).restrictScalars (ZMod 2)=(P.restrictScalars (ZMod 2)).map eF.toLinearMap := rfl
    rw [heq,←Submodule.map_inf _ eF.injective]
    exact ((eF.submoduleMap (U⊓P.restrictScalars (ZMod 2))).finrank_eq).symm.trans hI
  · intro Q hQ hneq
    let R:=Q.map e.symm.toLinearMap
    have hr:finrank K R=1:=((e.symm.submoduleMap Q).finrank_eq).symm.trans hQ
    have hRQ:R.map e.toLinearMap=Q := by
      rw [Submodule.map_equiv_eq_comap_symm,show R=Q.comap e.toLinearMap from Submodule.map_equiv_eq_comap_symm e.symm Q]
      ext p; simp
    have hn:R≠P:=fun h=>hneq (hRQ.symm.trans (congrArg (fun S:Submodule K (K×K)=>S.map e.toLinearMap) h))
    have hh:=hother R hr hn
    have heq:(R.map e.toLinearMap).restrictScalars (ZMod 2)=(R.restrictScalars (ZMod 2)).map eF.toLinearMap := rfl
    rw [←hRQ,heq,←Submodule.map_inf _ eF.injective]
    exact (((eF.submoduleMap (U⊓R.restrictScalars (ZMod 2))).finrank_eq).symm.trans_le hh)

theorem club_vertical_free_general (k n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsClub k n U)(hc:Fintype.card K=2^n) :
    ∃W:Submodule (ZMod 2) (K×K),IsClub k n W ∧ ∀p∈W,p.1=0→p=0 := by
  obtain ⟨t,ht⟩ := missing_line n U hu.1 hc
  let e:=chart t
  let eF:=e.restrictScalars (ZMod 2)
  refine ⟨U.map eF.toLinearMap,club_map_invariant_general e k n U hu,?_⟩
  intro p hp h0
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hp
  have hv0:v=0:=ht v hv ((chart_fst_zero t v).mp h0)
  rw [hv0,map_zero]
theorem club_graph_form_general (k n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsClub k n U)(hc:Fintype.card K=2^n) :
    ∃ (W:Submodule (ZMod 2) (K×K)) (f:K→ₗ[ZMod 2] K),IsClub k n W ∧
      ∀ p:K×K,p∈W ↔ p.2=f p.1 := by
  obtain ⟨W,hW,hvert⟩ := club_vertical_free_general k n U hu hc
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
    rw [←Nat.card_eq_fintype_card,club_card,hW.1,hc]
  have hs : Function.Surjective π := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard)).mp hi
  let e:W≃ₗ[ZMod 2]K := LinearEquiv.ofBijective π ⟨hi,hs⟩
  let f : K→ₗ[ZMod 2] K := ((LinearMap.snd (ZMod 2) K K).comp W.subtype).comp e.symm.toLinearMap
  refine ⟨W,f,hW,?_⟩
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
theorem slope_fiber_spectrum_general (k n:ℕ)(hk:0<k)(U:Submodule (ZMod 2) (K×K))
    (hu:IsClub k n U)(hc:Fintype.card K=2^n) :
    ∃ f:K→ₗ[ZMod 2] K,∃ w:K,Nat.card (slopeFiber f w)=2^k-1 ∧
      ∀ a:K,a≠w → Nat.card (slopeFiber f a)≤1 := by
  obtain ⟨W,f,hW,hgraph⟩ := club_graph_form_general k n U hu hc
  obtain ⟨_,P,hP,hI,hother⟩:=hW
  obtain ⟨t,ht⟩:=projectiveLine_surj P hP
  cases t with
  | none =>
    rw [←ht] at hI
    have he : W⊓(projectiveLine (none:Option K)).restrictScalars (ZMod 2)=⊥ := by
      ext p
      constructor
      · intro hp
        have h0 := (mem_vertical p).mp hp.2
        rw [Submodule.mem_bot]
        ext
        · exact h0
        · rw [(hgraph _).mp hp.1,h0,map_zero]; rfl
      · intro hp
        rw [Submodule.mem_bot] at hp
        rw [hp]
        exact Submodule.zero_mem _
    rw [he,finrank_bot] at hI
    omega
  | some w =>
    refine ⟨f,w,?_,?_⟩
    · rw [slopeFiber_card W f hgraph,ht,hI]
    · intro a ha
      have hn : projectiveLine (some a)≠P := by
        rw [←ht]
        intro h
        exact ha (Option.some.inj (projectiveLine_injective h))
      have hh := hother _ (projectiveLine_finrank (some a)) hn
      rw [slopeFiber_card W f hgraph]
      have hh' : finrank (ZMod 2) ↥(W⊓(projectiveLine (some a)).restrictScalars (ZMod 2))=0 ∨
          finrank (ZMod 2) ↥(W⊓(projectiveLine (some a)).restrictScalars (ZMod 2))=1 := by omega
      rcases hh' with h0|h1
      · simp [h0]
      · simp [h1]

end
end BinaryTwoClub
