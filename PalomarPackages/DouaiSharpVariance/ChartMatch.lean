module
public import NonadjacentNull

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

/-- The analytic true-height chart produces precisely the same
saturated integral ridge chart used in the fan's area computation. -/
noncomputable def ridgeChart_from_true (u z:L k)
    (e:(Fin (k+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin k→ℤ)))
    (hL:(DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)≠0)
    (gu:∀ x,(trueChart e _ hL x).1=dotProduct (castVec (reindexZ u)) x)
    (gz:∀ x,(trueChart e _ hL x).2.1=dotProduct (castVec (reindexZ z)) x) :
    RidgeChart u z := by
  let IZ : L k≃ₗ[ℤ](Fin (k+2)→ℤ):=LinearEquiv.funCongrLeft ℤ ℤ (dimEquiv k)
  let IR : RV (Dim k)≃ₗ[ℝ](Fin (k+2)→ℝ):=LinearEquiv.funCongrLeft ℝ ℝ (dimEquiv k)
  let I:=IZ.trans e
  let E:=IR.trans (productRealExtend e)
  have hcompat:∀ x:L k,E (castVec x)=
    (((I x).1:ℝ),((I x).2.1:ℝ),fun i=>((I x).2.2 i:ℝ)) := by
    intro x
    change productRealExtend e (fun j=>(IZ x j:ℝ))=_
    exact productRealExtend_cast e (IZ x)
  have hfirst:∀ x:RV (Dim k),(E x).1=scalar (castVec u) x := by
    intro x
    have h:=gu (IR x)
    change (E x).1=dotProduct (fun i=>(reindexZ u i:ℝ)) (reindexR x) at h
    rwa [reindex_scalar] at h
  have hsecond:∀ x:RV (Dim k),scalar (castVec z) x=(E x).1-(dualLength u z:ℝ)*(E x).2.1 := by
    intro x
    have h:=gz (IR x)
    change (E x).1-(DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)*(E x).2.1=
      dotProduct (fun i=>(reindexZ z i:ℝ)) (reindexR x) at h
    rw [reindex_scalar,reindex_length] at h
    exact h.symm
  refine ⟨I,E,hcompat,?_,?_,hfirst,hsecond⟩
  · intro x
    have h:=hfirst (castVec x)
    rw [hcompat,←cast_dotI] at h
    change ((I x).1:ℝ)=(dotI u x:ℝ) at h
    exact_mod_cast h
  · intro x
    have h:=hsecond (castVec x)
    rw [hcompat,←cast_dotI] at h
    change (dotI z x:ℝ)=((I x).1:ℝ)-(dualLength u z:ℝ)*((I x).2.1:ℝ) at h
    exact_mod_cast h

theorem chart_from_true_section (P:ReflexiveHV (Dim k)) (u z:L k)
    (e:(Fin (k+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin k→ℤ)))
    (hL:(DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)≠0)
    (gu:∀ x,(trueChart e _ hL x).1=dotProduct (castVec (reindexZ u)) x)
    (gz:∀ x,(trueChart e _ hL x).2.1=dotProduct (castVec (reindexZ z)) x) :
    ridgeBody P (ridgeChart_from_true u z e hL gu gz)=
      ridgeSection (trueChart e _ hL) (reindexed P).normals := by
  let C:=ridgeChart_from_true u z e hL gu gz
  let g:=trueChart e _ hL
  ext y
  have he:reindexR (C.real.symm (1,0,y))=g.symm (1,1,y) := by
    apply g.injective
    rw [g.apply_symm_apply]
    let x:=C.real.symm (1,0,y)
    have hh:C.real x=(1,0,y):=C.real.apply_symm_apply _
    change productRealExtend e (reindexR x)=(1,0,y) at hh
    change heightShear _ (productRealExtend e (reindexR x))=(1,1,y)
    rw [hh]
    simp [heightShear]
  change C.real.symm (1,0,y)∈polyBody P↔g.symm (1,1,y)∈DouaiSharp.bodyOn (reindexed P).normals
  rw [reindexed_body]
  change _↔finToRV (g.symm (1,1,y))∈polyBody P
  rw [←he,finToRV_reindex]

theorem ridgeNormVolume_eq_true_section (P:ReflexiveHV (Dim k))
    (hstrict:∀ u∈P.normals,FacetStrict P u) {u z:L k} (hp:(u,z)∈adjacentPairs P)
    (e:(Fin (k+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin k→ℤ)))
    (hL:(DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)≠0)
    (gu:∀ x,(trueChart e _ hL x).1=dotProduct (castVec (reindexZ u)) x)
    (gz:∀ x,(trueChart e _ hL x).2.1=dotProduct (castVec (reindexZ z)) x) :
    ridgeNormVolume P u z=
      (k.factorial:ℝ)*(volume (ridgeSection (trueChart e _ hL) (reindexed P).normals)).toReal := by
  obtain ⟨G,hu,hG⟩:=P.exists_smooth_radial_refinement
  let F:=smoothMatrixFanToFan G hu
  have hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z:=fun _ hs=>P.normalProfile_exists G hG hu hs
  rw [ridgeNormVolume_glue P F (fun _=>rfl) hprof hstrict hp]
  obtain ⟨hu',hz',hne,hr⟩:=(mem_adjacentPairs P u z).mp hp
  let C:=ridgeChart_from_true u z e hL gu gz
  have he:=ridgeBody_normalized_volume P F (fun _=>rfl) hprof hu' hz' (hstrict u hu') (hstrict z hz') hne hr C
  rw [chart_from_true_section P u z e hL gu gz] at he
  exact he.symm

#print axioms chart_from_true_section
#print axioms ridgeNormVolume_eq_true_section
end DouaiBarycentric


