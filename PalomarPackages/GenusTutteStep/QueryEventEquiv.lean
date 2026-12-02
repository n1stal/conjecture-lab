module
public import ExtraPredicate
public import AnchorProfileBridge
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E] {m d:ℕ}

abbrev QueryEvent (M:Matroid E)(s:Fin m→ℕ)(J:Finset (Finset (Fin m)))(d:ℕ)
    (v:Finset (Fin m)→ℕ):= {T:Tuple E ((m+3)+d) //
      fullPredicate s (loopGroup M).card (coloopGroup M).card (Fintype.card E)
        M.eRank.toNat (requestOf J d) v (genusProfile M T)}

abbrev AnchorAgreement (M:Matroid E)(s:Fin m→ℕ)(J:Finset (Finset (Fin m)))
    (v:Finset (Fin m)→ℕ):= {A:AnchorData M m s // agrees J v (labelledRank M A.val)}

def queryAnchor (M:Matroid E){s:Fin m→ℕ}(T:Tuple E ((m+3)+d))
    (hT:AnchorSpec m s (loopGroup M).card (coloopGroup M).card (Fintype.card E)
        M.eRank.toNat (restrictProfile (m+3) d (genusProfile M T))) : AnchorTuple M s :=
  ⟨restrictTuple (m+3) d T,by rw [genusProfile_restrict];exact hT⟩

theorem queryAnchor_val (M:Matroid E){s:Fin m→ℕ}(T:Tuple E ((m+3)+d))
    (hT:AnchorSpec m s (loopGroup M).card (coloopGroup M).card (Fintype.card E)
        M.eRank.toNat (restrictProfile (m+3) d (genusProfile M T))) :
    (queryAnchor M T hT).val=restrictTuple (m+3) d T := rfl

theorem query_extra_iff (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(hJ:J.card≤d)(v:Finset (Fin m)→ℕ)
    (T:Tuple E ((m+3)+d))
    (hT:AnchorSpec m s (loopGroup M).card (coloopGroup M).card (Fintype.card E)
        M.eRank.toNat (restrictProfile (m+3) d (genusProfile M T))) :
    let A:=anchor_profile_equiv M hM hsize (queryAnchor M T hT)
    extraPredicate s (requestOf J d) v (genusProfile M T) ↔
      (∀j,T (Fin.natAdd (m+3) j)=extraJoin A.val (requestOf J d) j) ∧
      agrees J v (labelledRank M A.val) := by
  let A:=anchor_profile_equiv M hM hsize (queryAnchor M T hT)
  change extraPredicate s (requestOf J d) v (genusProfile M T) ↔
      (∀j,T (Fin.natAdd (m+3) j)=extraJoin A.val (requestOf J d) j) ∧
      agrees J v (labelledRank M A.val)
  have hA : A.val=anchorExtract (queryAnchor M T hT).val := anchorDataOfTuple_spec M hM hsize _
  have hB : ∀i,T (Fin.castAdd d (clsIdx m i))=A.val i := by
    intro i
    rw [hA]
    rfl
  have hplace:=anchor_tuple_placement M hM hsize (queryAnchor M T hT)
  have hL : T (Fin.castAdd d (loopIdx m))=loopGroup M := hplace.1
  have hC : T (Fin.castAdd d (coloopIdx m))=coloopGroup M := hplace.2.1
  have hs:∀i,(A.val i).card=s i:=A.property.2.2
  rw [extra_predicate_iff M T A.val (loopGroup M) (coloopGroup M) s (requestOf J d) v hB hL hC hs
    (anchor_cover M hM A) (anchor_class_disjoint M A) (fun i=>(anchor_loop_disjoint M A i).symm) (fun i=>(anchor_coloop_disjoint M A i).symm)]
  rw [request_agrees_iff J hJ v (labelledRank M A.val)]

def queryEventToAgreement (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(hJ:J.card≤d)(v:Finset (Fin m)→ℕ)
    (T:QueryEvent M s J d v) : AnchorAgreement M s J v :=
  ⟨anchor_profile_equiv M hM hsize (queryAnchor M T.val T.property.1),
    ((query_extra_iff M hM hsize J hJ v T.val T.property.1).mp T.property.2).2⟩

def queryEventJoin (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(d:ℕ)(v:Finset (Fin m)→ℕ)
    (A:AnchorAgreement M s J v) : Tuple E ((m+3)+d) :=
  Fin.addCases ((anchor_profile_equiv M hM hsize).symm A.val).val (extraJoin A.val.val (requestOf J d))

theorem queryEventJoin_anchor (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(d:ℕ)(v:Finset (Fin m)→ℕ)(A:AnchorAgreement M s J v) :
    restrictTuple (m+3) d (queryEventJoin M hM hsize J d v A)=((anchor_profile_equiv M hM hsize).symm A.val).val := by
  funext i
  simp [restrictTuple,queryEventJoin]

theorem queryEventJoin_anchor_spec (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(d:ℕ)(v:Finset (Fin m)→ℕ)(A:AnchorAgreement M s J v) :
    AnchorSpec m s (loopGroup M).card (coloopGroup M).card (Fintype.card E)
        M.eRank.toNat (restrictProfile (m+3) d (genusProfile M (queryEventJoin M hM hsize J d v A))) := by
  rw [←genusProfile_restrict,queryEventJoin_anchor]
  exact ((anchor_profile_equiv M hM hsize).symm A.val).property

theorem queryEventJoin_recover (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(d:ℕ)(v:Finset (Fin m)→ℕ)(A:AnchorAgreement M s J v) :
    anchor_profile_equiv M hM hsize (queryAnchor M (queryEventJoin M hM hsize J d v A)
      (queryEventJoin_anchor_spec M hM hsize J d v A))=A.val := by
  rw [show queryAnchor M (queryEventJoin M hM hsize J d v A)
      (queryEventJoin_anchor_spec M hM hsize J d v A)= (anchor_profile_equiv M hM hsize).symm A.val from
        Subtype.ext (queryEventJoin_anchor M hM hsize J d v A)]
  exact (anchor_profile_equiv M hM hsize).apply_symm_apply A.val

def queryEventFromAgreement (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(hJ:J.card≤d)(v:Finset (Fin m)→ℕ)
    (A:AnchorAgreement M s J v) : QueryEvent M s J d v := by
  let T:=queryEventJoin M hM hsize J d v A
  let hT:=queryEventJoin_anchor_spec M hM hsize J d v A
  refine ⟨T,hT,?_⟩
  apply (query_extra_iff M hM hsize J hJ v T hT).mpr

  rw [queryEventJoin_recover M hM hsize J d v A]
  refine ⟨?_,A.property⟩
  intro j
  simp [T,queryEventJoin]

def query_event_equiv (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (J:Finset (Finset (Fin m)))(d:ℕ)(hJ:J.card≤d)(v:Finset (Fin m)→ℕ) :
    QueryEvent M s J d v ≃ AnchorAgreement M s J v where
  toFun := queryEventToAgreement M hM hsize J hJ v
  invFun := queryEventFromAgreement M hM hsize J hJ v
  left_inv T := by
    apply Subtype.ext
    change queryEventJoin M hM hsize J d v (queryEventToAgreement M hM hsize J hJ v T)=T.val
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      have he: ((anchor_profile_equiv M hM hsize).symm (queryEventToAgreement M hM hsize J hJ v T).val).val =
          (queryAnchor M T.val T.property.1).val := by
        change ((anchor_profile_equiv M hM hsize).symm ((anchor_profile_equiv M hM hsize) (queryAnchor M T.val T.property.1))).val = _
        rw [(anchor_profile_equiv M hM hsize).symm_apply_apply]
      simp [queryEventJoin,he,queryAnchor,restrictTuple]
    · intro j
      have htail:=((query_extra_iff M hM hsize J hJ v T.val T.property.1).mp T.property.2).1 j
      change T.val (Fin.natAdd (m+3) j)=extraJoin (queryEventToAgreement M hM hsize J hJ v T).val.val (requestOf J d) j at htail
      simpa [queryEventJoin] using htail.symm
  right_inv A := by
    apply Subtype.ext
    change anchor_profile_equiv M hM hsize (queryAnchor M (queryEventJoin M hM hsize J d v A)
      (queryEventJoin_anchor_spec M hM hsize J d v A))=A.val
    exact queryEventJoin_recover M hM hsize J d v A

#print axioms query_event_equiv
end
end GenusTutteStep
