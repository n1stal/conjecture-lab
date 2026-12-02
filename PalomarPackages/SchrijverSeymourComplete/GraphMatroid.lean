module
public import GraphIncidence
public import MatroidBridge
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Free
@[expose] public section
namespace DeterminantalKneser
open Set Submodule BigOperators Module
noncomputable section
set_option linter.unusedSectionVars false
variable {V E:Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma li_iff_span_card (v:E→V→ℚ) (A:Set E) :
    LinearIndepOn ℚ v A ↔ A.ncard=finrank ℚ (span ℚ (v '' A)) := by
  classical
  let : Fintype A:=Fintype.ofFinite _
  have hr : Set.range (fun e:A=>v e.val)=v '' A:=by aesop
  rw [LinearIndepOn,linearIndependent_iff_card_eq_finrank_span,hr,Set.finrank]
  simp

lemma li_aug (v:E→V→ℚ) {A B:Set E} (ha:LinearIndepOn ℚ v A)
    (hb:LinearIndepOn ℚ v B) (hcard:A.ncard<B.ncard) :
    ∃e∈B,e∉A ∧ LinearIndepOn ℚ v (insert e A) := by
  by_contra h
  have hsub:span ℚ (v '' B)≤span ℚ (v '' A):=by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hc
    have hn:e∉A:=fun hm=>hc (subset_span ⟨e,hm,rfl⟩)
    exact h ⟨e,he,hn,ha.insert hc⟩
  have hh:=Submodule.finrank_mono hsub
  rw [←(li_iff_span_card v A).mp ha,←(li_iff_span_card v B).mp hb] at hh
  omega

def graphMatroid (s t:E→V) : Matroid E :=
  (IndepMatroid.ofFinite Set.finite_univ (LinearIndepOn ℚ (incidenceVec s t))
    (linearIndepOn_empty _ _) (fun {_ _} h hs=>h.mono hs) (fun {_ _} hI hJ hlt=>li_aug _ hI hJ hlt) (fun {_} _=>subset_univ _)).matroid

lemma graphMatroid_ground (s t:E→V) : (graphMatroid s t).E=univ := rfl

theorem graphMatroid_indep (s t:E→V) (A:Set E) :
    (graphMatroid s t).Indep A ↔ LinearIndepOn ℚ (incidenceVec s t) A := IndepMatroid.matroid_indep_iff

theorem graphMatroid_forest (s t:E→V) (A:Set E) :
    (graphMatroid s t).Indep A ↔ A.ncard+Fintype.card (edgeGraph s t A).ConnectedComponent=
      Fintype.card V := by
  rw [graphMatroid_indep,li_iff_span_card]
  change A.ncard=Module.finrank ℚ (incidenceSpan s t A) ↔ _
  have h:=incidenceSpan_rank_add s t A
  omega

theorem graphMatroid_rank_add (s t:E→V) (A:Set E) :
    ((graphMatroid s t).eRk A).toNat+Fintype.card (edgeGraph s t A).ConnectedComponent=
      Fintype.card V := by
  let M:=graphMatroid s t
  obtain ⟨B,hB⟩:=M.exists_isBasis' A
  have hi := (graphMatroid_indep s t B).mp hB.indep
  have hspan : incidenceSpan s t B=incidenceSpan s t A:=by
    apply le_antisymm (span_mono (image_mono hB.subset))
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hdep
    have hn:e∉B:=fun hm=>hdep (subset_span ⟨e,hm,rfl⟩)
    have hins := hi.insert hdep
    exact hB.insert_not_indep ⟨he,hn⟩ ((graphMatroid_indep s t _).mpr hins)
  have hc := (li_iff_span_card _ _).mp hi
  change B.ncard=Module.finrank ℚ (incidenceSpan s t B) at hc
  rw [hspan] at hc
  have hr:=hB.encard_eq_eRk
  have hr':B.ncard=(M.eRk A).toNat:=by
    have hh:=congrArg ENat.toNat hr
    exact hh
  change (M.eRk A).toNat+_=_
  rw [←hr',hc]
  exact incidenceSpan_rank_add s t A

def fullIncidence (s t:E→V) (e:E) : incidenceSpan s t univ :=
  ⟨incidenceVec s t e,subset_span ⟨e,mem_univ e,rfl⟩⟩

def reducedIncidence (s t:E→V) : E→Fin (Module.finrank ℚ (incidenceSpan s t univ))→ℚ :=
  (Module.finBasis ℚ (incidenceSpan s t univ)).equivFun ∘ fullIncidence s t

theorem graphMatroid_matrixRepresents (s t:E→V) :
    MatrixRepresents (graphMatroid s t) (reducedIncidence s t) := by
  refine ⟨graphMatroid_ground s t,?_⟩
  intro A
  rw [graphMatroid_indep]
  unfold LinearIndepOn
  let U:=incidenceSpan s t (univ:Set E)
  let e:U≃ₗ[ℚ] (Fin (finrank ℚ U)→ℚ):=(Module.finBasis ℚ U).equivFun
  change LinearIndependent ℚ (fun x:A=>incidenceVec s t x.val) ↔
    LinearIndependent ℚ (fun x:A=>e (fullIncidence s t x.val))
  constructor
  · intro h
    have hU:LinearIndependent ℚ (fun x:A=>fullIncidence s t x.val) :=
      LinearIndependent.of_comp U.subtype h
    exact hU.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  · intro h
    have hU:LinearIndependent ℚ (fun x:A=>fullIncidence s t x.val) :=
      LinearIndependent.of_comp e.toLinearMap h
    exact hU.map' U.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

theorem reducedIncidence_span (s t:E→V) :
    span ℚ (range (reducedIncidence s t))=⊤ := by
  let U:=incidenceSpan s t (univ:Set E)
  let e:U≃ₗ[ℚ] (Fin (finrank ℚ U)→ℚ):=(Module.finBasis ℚ U).equivFun
  have hspan:span ℚ (range (fullIncidence s t))=⊤:=by
    have hm:Submodule.map U.subtype (span ℚ (range (fullIncidence s t)))=U:=by
      rw [Submodule.map_span]
      have he:U.subtype '' range (fullIncidence s t)=incidenceVec s t '' univ:=by
        ext x
        constructor
        · rintro ⟨_,⟨a,rfl⟩,rfl⟩
          exact ⟨a,mem_univ _,rfl⟩
        · rintro ⟨a,_,rfl⟩
          exact ⟨fullIncidence s t a,⟨a,rfl⟩,rfl⟩
      rw [he]
      rfl
    apply top_unique
    intro x _
    have hx:x.val∈Submodule.map U.subtype (span ℚ (range (fullIncidence s t))):=by rw [hm];exact x.property
    obtain ⟨y,hy,he⟩:=hx
    exact Subtype.ext he ▸ hy
  change span ℚ (range (e ∘ fullIncidence s t))=⊤
  rw [Set.range_comp]
  change span ℚ (Set.image e.toLinearMap (Set.range (fullIncidence s t)))=⊤
  rw [←Submodule.map_span,hspan]
  apply top_unique
  intro z _
  obtain ⟨u,hu⟩:=e.surjective z
  exact ⟨u,mem_top,hu⟩

theorem graphMatroid_rank_connected (s t:E→V) (hG:(edgeGraph s t (univ:Set E)).Connected) :
    (graphMatroid s t).eRank.toNat+1=Fintype.card V := by
  have h:=graphMatroid_rank_add s t Set.univ
  have hc: Fintype.card (edgeGraph s t (univ:Set E)).ConnectedComponent=1:=by
    rw [←Nat.card_eq_fintype_card]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr hG
  rw [hc,←graphMatroid_ground s t,Matroid.eRk_ground] at h
  exact h

theorem graphMatroid_base_iff (s t:E→V) (hG:(edgeGraph s t (univ:Set E)).Connected)
    (A:Set E) :
    (graphMatroid s t).IsBase A ↔ (edgeGraph s t A).Connected ∧ A.ncard+1=Fintype.card V := by
  let M:=graphMatroid s t
  have hr:=graphMatroid_rank_connected s t hG
  change M.eRank.toNat+1=Fintype.card V at hr
  have hcomp:(Fintype.card (edgeGraph s t A).ConnectedComponent=1) ↔ (edgeGraph s t A).Connected:=by
    rw [←Nat.card_eq_fintype_card]
    exact SimpleGraph.card_connectedComponent_eq_one_iff
  constructor
  · intro hA
    have h1:= (graphMatroid_forest s t A).mp hA.indep
    have h2:A.ncard=M.eRank.toNat:=congrArg ENat.toNat hA.encard_eq_eRank
    refine ⟨hcomp.mp ?_,?_⟩
    · omega
    · omega
  · rintro ⟨hA,hcard⟩
    have hi:(graphMatroid s t).Indep A:=(graphMatroid_forest s t A).mpr (by rw [hcomp.mpr hA];exact hcard)
    apply hi.isBase_of_eRk_ge (Set.toFinite _)
    rw [hi.eRk_eq_encard]
    change M.eRank≤A.encard
    have hc:A.ncard=M.eRank.toNat:=by omega
    have he:M.eRank≠⊤:=by
      obtain ⟨B,hB⟩:=M.exists_isBase
      rw [←hB.encard_eq_eRank]
      exact (Set.Finite.encard_lt_top (Set.toFinite _)).ne
    rw [←ENat.natCast_toNat he,←hc,←Set.Finite.cast_ncard_eq (Set.toFinite A)]

#print axioms graphMatroid_matrixRepresents
#print axioms graphMatroid_base_iff
end
end DeterminantalKneser
