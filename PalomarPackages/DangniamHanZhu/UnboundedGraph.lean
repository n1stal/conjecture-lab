module
public import UnboundedBasics
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {d:ℕ}

theorem full_family_from_test (O:DotIso (Site d)) {k:ℕ} (h3:3≤k)
    (hn:∀m:Fin k→Setting (Site d),completeTwoFamily m→(⨆ j,test O (m j))≠⊤) :
    ∃ G:SimpleGraph (Site d),localCoverNumber G=3 ∧ k<localTwoCoverNumber G := by
  obtain ⟨G,e,b,a,hreal⟩:=graph_realize_pair (paramX O) (paramZ O) (param_joint O) (param_isotropic O)
  let r:=relabelSetting b a
  have hTest (m:Setting (Site d)):(test O m).map e.toLinearMap=graphTest G (r m):=by
    rw [test_pair_eq]
    exact hreal m
  have htop:(⊤:Submodule K (Vec (Site d))).map e.toLinearMap=⊤:=by
    rw [Submodule.map_top,LinearMap.range_eq_top]
    exact e.surjective
  have hno:¬ completeTwoCoverN G k:=by
    rintro ⟨m,hm,htwo⟩
    let M:Fin k→Setting (Site d):=fun j=>r.symm (m j)
    have ht:completeTwoFamily M:=by
      intro v
      obtain ⟨p,q,hpq⟩:=htwo v
      refine ⟨(swapPerm (b v)).symm ((shearPerm (a v)).symm p),
        (swapPerm (b v)).symm ((shearPerm (a v)).symm q),?_⟩
      intro j
      rcases hpq j with h|h
      · left
        change (swapPerm (b v)).symm ((shearPerm (a v)).symm (m j v))=_
        rw [h]
      · right
        change (swapPerm (b v)).symm ((shearPerm (a v)).symm (m j v))=_
        rw [h]
    apply hn M ht
    apply Submodule.map_injective_of_injective (f:=e.toLinearMap) e.injective
    rw [Submodule.map_iSup,htop]
    simp only [hTest,M,Equiv.apply_symm_apply]
    exact hm
  have h3cover:coverN G 3:=by
    apply (coverN_complete_iff G 3).mpr
    refine ⟨fun j=>r (fun _=>j),?_⟩
    have hh:=homogeneous_cover O
    have hc:graphCovers G (r (fun _=>0)) (r (fun _=>1)) (r (fun _=>2)):=
      (covers_realize O G e r hTest _ _ _).mp hh
    rw [iSup_fin_three]
    exact hc
  have hnotwo:¬twoCoverN G k:=fun hk=>hno ((twoCoverN_complete_iff G k).mp hk)
  have hlt:k<localTwoCoverNumber G:=by
    by_contra h
    have hh:localTwoCoverNumber G≤k:=by omega
    have ht:twoCoverN G (localTwoCoverNumber G):=
      Nat.sInf_mem (s:={k|twoCoverN G k}) ⟨_,twoCover_exists G⟩
    obtain ⟨m,hm,hf⟩:=ht
    exact hnotwo ⟨padFamily m,pad_cover G m hh hm,pad_two m hf⟩
  have hle:localCoverNumber G≤3:=Nat.sInf_le h3cover
  have hge:3≤ localCoverNumber G:=by
    by_contra h
    have h2:localCoverNumber G≤2:=by omega
    have hh:coverN G (localCoverNumber G):=Nat.sInf_mem (s:={k|coverN G k}) ⟨3,h3cover⟩
    obtain ⟨m,hm⟩:=hh
    let N:Fin 2→PartialSetting (Site d):=padFamily m
    have hp:(⨆ j,partialTest G (N j))=⊤:=pad_cover G m h2 hm
    have ht:twoFamily N:=by
      intro v
      refine ⟨(N 0 v).getD 0,(N 1 v).getD 0,?_⟩
      intro j t ht
      fin_cases j
      · left
        exact (congrArg (fun t:Option (Fin 3)=>t.getD 0) ht).symm
      · right
        exact (congrArg (fun t:Option (Fin 3)=>t.getD 0) ht).symm
    exact hnotwo ⟨padFamily N,pad_cover G N (by omega) hp,pad_two N ht⟩
  exact ⟨G,le_antisymm hle hge,hlt⟩

end
end QuantumCover
