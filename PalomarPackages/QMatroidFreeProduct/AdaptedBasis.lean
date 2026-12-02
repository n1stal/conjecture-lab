module
public import FreeModel
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {F E1 E2:Type*}[Field F][Fintype E1][Fintype E2]
variable (U:Submodule F ((E1→F)×(E2→F)))

def projRestricted : U→ₗ[F] secondProjection U :=
  (LinearMap.snd F (E1→F) (E2→F)).comp U.subtype |>.codRestrict (secondProjection U)
    (fun u=>⟨u.val,u.property,rfl⟩)

theorem projRestricted_surj : Function.Surjective (projRestricted U) := by
  intro y
  obtain ⟨x,hx,he⟩:=y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def leftBasis : Fin (finrank F (firstSlice U))→(E1→F) :=
  fun j=>(Module.finBasis F (firstSlice U) j).val

def projBasis : Fin (finrank F (secondProjection U))→(E2→F) :=
  fun j=>(Module.finBasis F (secondProjection U) j).val

def liftMap : secondProjection U→ₗ[F] U :=
  Classical.choose ((projRestricted U).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (projRestricted_surj U)))

theorem liftMap_snd (y:secondProjection U):
    ((liftMap U y).val).2=y.val := by
  have h := Classical.choose_spec ((projRestricted U).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (projRestricted_surj U)))
  have hy := congrArg (fun f:secondProjection U→ₗ[F]secondProjection U=>f y) h
  exact congrArg Subtype.val hy

def liftBasis : Fin (finrank F (secondProjection U))→(E1→F)×(E2→F) :=
  fun j=>(liftMap U (Module.finBasis F (secondProjection U) j)).val

theorem liftBasis_snd (j:Fin (finrank F (secondProjection U))) :
    (liftBasis U j).2=projBasis U j:=liftMap_snd U _

theorem leftBasis_mem (j:Fin (finrank F (firstSlice U))) :
    (leftBasis U j,0)∈U := (Module.finBasis F (firstSlice U) j).property
theorem liftBasis_mem (j:Fin (finrank F (secondProjection U))) :
    liftBasis U j∈U := (liftMap U (Module.finBasis F (secondProjection U) j)).property

theorem projBasis_li : LinearIndependent F (projBasis U) :=
  (Module.finBasis F (secondProjection U)).linearIndependent.map'
    (secondProjection U).subtype (secondProjection U).ker_subtype

theorem leftBasis_span : span F (range (leftBasis U))=firstSlice U := by
  change span F (range ((firstSlice U).subtype ∘ Module.finBasis F (firstSlice U)))=_
  rw [Set.range_comp,←Submodule.map_span,(Module.finBasis F (firstSlice U)).span_eq,Submodule.map_top]
  exact Submodule.range_subtype _

theorem projBasis_span : span F (range (projBasis U))=secondProjection U := by
  change span F (range ((secondProjection U).subtype ∘ Module.finBasis F (secondProjection U)))=_
  rw [Set.range_comp,←Submodule.map_span,(Module.finBasis F (secondProjection U)).span_eq,Submodule.map_top]
  exact Submodule.range_subtype _

theorem adapted_span :
    span F (range (fun j=> (leftBasis U j, (0:(E2→F)))) ∪ range (liftBasis U))=U := by
  let P:=span F (range (fun j=> (leftBasis U j, (0:(E2→F)))) ∪ range (liftBasis U))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact leftBasis_mem U j
    · exact liftBasis_mem U j
  · intro x hx
    let y:secondProjection U:=projRestricted U ⟨x,hx⟩
    let z:U:=liftMap U y
    have hy:z.val.2=x.2:=liftMap_snd U y
    have hdiff:(x.1-z.val.1, (0:(E2→F)))∈U:=by
      have hh:=U.sub_mem hx z.property
      have he:x-z.val=(x.1-z.val.1, (0:(E2→F))):=by ext <;> simp [hy]
      rwa [he] at hh
    have hL:x.1-z.val.1∈firstSlice U:=hdiff
    have hm:(x.1-z.val.1, (0:(E2→F)))∈P:=by
      rw [←leftBasis_span U] at hL
      let g:=LinearMap.inl F (E1→F) (E2→F)
      have hle:(span F (range (leftBasis U))).map g≤P:=by
        rw [Submodule.map_span,←Set.range_comp]
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact subset_span (Or.inl ⟨j,rfl⟩)
      exact hle ⟨x.1-z.val.1,hL,rfl⟩
    have hz:z.val∈P:=by
      let b:=Module.finBasis F (secondProjection U)
      have he:∑j:Fin (finrank F (secondProjection U)),(b.repr y j) • liftBasis U j=z.val:=by
        let g:=U.subtype.comp (liftMap U)
        have h:=congrArg g (b.sum_repr y)
        rw [map_sum] at h
        simp only [map_smul] at h
        exact h
      rw [←he]
      apply Submodule.sum_mem
      intro j _
      apply smul_mem
      exact subset_span (Or.inr ⟨j,rfl⟩)
    have he:(x.1-z.val.1, (0:(E2→F)))+z.val=x:=by
      ext <;> simp [hy]
    rw [←he]
    exact P.add_mem hm hz

#print axioms adapted_span
#print axioms projBasis_li
end
end QFreeProduct
