module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F E B J:Type*} [hFieldF:Field F] [hFiniteE:Fintype E] [hFiniteB:Fintype B] [hFiniteJ:Fintype J]

/-- Matrices whose column space lies in the ordinary dot-product annihilator of U. -/
def orthCode (U:Submodule F (E→F)):Submodule F (Matrix E B F) where
  carrier:= {M | ∀ u∈U,∀ b:B,∑e:E,u e*M e b=0}
  zero_mem':=by simp
  add_mem':=by
    intro M N hM hN u hu b
    change ∑ e:E,u e*(M e b+N e b)=0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,hM u hu b,hN u hu b,add_zero]
  smul_mem':=by
    intro a M hM u hu b
    change ∑ e:E,u e*(a*M e b)=0
    simp_rw [mul_left_comm (u _) a]
    rw [←Finset.mul_sum,hM u hu b,mul_zero]

def matrixCodeRank (C:Submodule F (Matrix E B F))(U:Submodule F (E→F)):ℕ:=
  finrank F C-finrank F ↥(C⊓orthCode U)

def codeRestriction (Y:Matrix E J F):Matrix E B F→ₗ[F]Matrix J B F:=
  { toFun:=fun M=>Y.transpose*M
    map_add' := by intro M N; exact Matrix.mul_add _ _ _
    map_smul' := by intro a M; exact Matrix.mul_smul _ _ _ }

theorem restriction_ker (Y:Matrix E J F)(U:Submodule F (E→F))
    (hY:LinearMap.range Y.mulVecLin=U):(codeRestriction (B:=B) Y).ker=orthCode U:=by
  classical
  ext M
  rw [LinearMap.mem_ker]
  change Y.transpose*M=0 ↔ ∀u∈U,∀b:B,∑e:E,u e*M e b=0
  constructor
  · intro h u hu b
    have hu':u∈LinearMap.range Y.mulVecLin:=hY.symm ▸ hu
    obtain ⟨v,hv⟩:=hu'
    rw [←hv]
    change ∑e:E,(∑j:J,Y e j*v j)*M e b=0
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have h0:=congrFun (congrFun h j) b
    change ∑ e:E,Y e j*M e b=0 at h0
    calc
      _=v j*(∑e:E,Y e j*M e b):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro _ _
        ring
      _=0:=by rw [h0,mul_zero]
  · intro h
    ext j b
    have hj:Y.col j∈U:=by
      rw [←hY,Matrix.range_mulVecLin]
      exact subset_span ⟨j,rfl⟩
    exact h _ hj b

theorem matrixCodeRank_range (C:Submodule F (Matrix E B F))(U:Submodule F (E→F))
    (Y:Matrix E J F)(hY:LinearMap.range Y.mulVecLin=U):
    matrixCodeRank C U=finrank F (LinearMap.range ((codeRestriction Y).comp C.subtype)):=by
  let f: C→ₗ[F] Matrix J B F:=(codeRestriction Y).comp C.subtype
  have hk:f.ker=(C⊓orthCode U).comap C.subtype:=by
    ext M
    rw [LinearMap.mem_ker]
    change codeRestriction Y M.val=0 ↔ M.val∈C⊓orthCode U
    rw [←LinearMap.mem_ker,restriction_ker Y U hY,Submodule.mem_inf]
    exact ⟨fun h=>⟨M.property,h⟩,And.right⟩
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw [hk,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h
  unfold matrixCodeRank
  change finrank F C - finrank F ↥(C⊓orthCode U) = finrank F f.range
  omega

#print axioms matrixCodeRank_range
end
end PureMulti
