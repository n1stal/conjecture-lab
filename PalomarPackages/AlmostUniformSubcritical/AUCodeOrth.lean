module
public import AUOrth
public import MatrixCodeModel
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix LinearMap
noncomputable section
set_option linter.unusedSectionVars false
variable {F:Type*}[Field F] {n m:ℕ}

theorem auDotOrth_dim_sub (U:Submodule F (Fin n→F)):finrank F (auDotOrth U)=n-finrank F U:=by
  have h:=auDotOrth_dim U
  omega

theorem auDotOrth_top:auDotOrth (⊤:Submodule F (Fin n→F))=⊥:=by
  rw [←Submodule.finrank_eq_zero,auDotOrth_dim_sub]
  simp

theorem orthCode_range_iff (U:Submodule F (Fin n→F))(A:Matrix (Fin n) (Fin m) F):
    A∈orthCode U ↔ A.mulVecLin.range≤auDotOrth U:=by
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  change (∀u∈U,∀b:Fin m,∑i:Fin n,u i*A i b=0) ↔ Set.range A.col ⊆ (auDotOrth U:Set (Fin n→F))
  constructor
  · intro h x hx
    obtain ⟨j,rfl⟩:=hx
    apply mem_auDotOrth.mpr
    exact fun u hu=>h u hu j
  · intro h u hu b
    exact mem_auDotOrth.mp (h (Set.mem_range_self b)) u hu

theorem orthCode_top : orthCode (B:=Fin m) (⊤:Submodule F (Fin n→F))=⊥:=by
  ext A
  rw [orthCode_range_iff,auDotOrth_top,le_bot_iff,LinearMap.range_eq_bot]
  change A.mulVecLin=0 ↔ A=0
  constructor
  · intro h
    apply (Matrix.toLin' (R:=F) (m:=Fin n) (n:=Fin m)).injective
    rw [Matrix.toLin'_apply',h,map_zero]
  · rintro rfl
    simp

theorem rankCode_of_mem_nonzero (C:Submodule F (Matrix (Fin n) (Fin m) F))
    (U:Submodule F (Fin n→F))(A:Matrix (Fin n) (Fin m) F)(hA:A∈C)(hz:A≠0)(hU:A∈orthCode U):
    matrixCodeRank C U<finrank F C:=by
  have hone:0<finrank F ↥(C⊓orthCode U):=by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨A,hA,hU⟩,fun H=>hz (congrArg Subtype.val H)⟩
  have hdim:=Submodule.finrank_mono (show C⊓orthCode U≤C from inf_le_left)
  unfold matrixCodeRank
  omega

#print axioms orthCode_range_iff
#print axioms rankCode_of_mem_nonzero
end
end PureMulti
