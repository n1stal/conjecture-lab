module
public import NPNoScalarRep
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [hFieldF:Field F] [hFieldK:Field K]

/-- Extension-field vectors whose dot products with every base-field vector of U
vanish, i.e. the vectors having row support in U's orthogonal complement. -/
def vectorOrthCode (f:F→+*K) (U:Submodule F (Fin 9→F)) : Submodule K (Fin 9→K) where
  carrier := {x | ∀ u∈U,∑ i:Fin 9,f (u i)*x i=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u hu
    change (∑ i:Fin 9,f (u i)*(x i+y i))=0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,hx u hu,hy u hu,add_zero]
  smul_mem' := by
    intro a x hx u hu
    change (∑ i:Fin 9,f (u i)*(a*x i))=0
    simp_rw [mul_left_comm (f _) a]
    rw [←Finset.mul_sum,hx u hu,mul_zero]

def vectorCodeRank (f:F→+*K) (C:Submodule K (Fin 9→K)) (U:Submodule F (Fin 9→F)) : ℕ :=
  finrank K C-finrank K ↥(C⊓vectorOrthCode f U)

theorem vector_orth_ker (f:F→+*K) (U:Submodule F (Fin 9→F))
    (Y:Matrix (Fin 9) (Fin 9) F) (hY:LinearMap.range Y.mulVecLin=U) :
    ((Y.map f).transpose.mulVecLin).ker=vectorOrthCode f U := by
  ext x
  rw [LinearMap.mem_ker]
  change (Y.map f).transpose *ᵥ x=0 ↔ ∀u∈U,∑i:Fin 9,f (u i)*x i=0
  constructor
  · intro hx u hu
    obtain ⟨v,hv⟩ := (hY.symm ▸ hu : u∈LinearMap.range Y.mulVecLin)
    change Y*ᵥv=u at hv
    have hm : f∘u=(Y.map f) *ᵥ (f∘v) := by
      rw [←hv]
      funext i
      exact RingHom.map_mulVec f Y v i
    change (f∘u) ⬝ᵥ x=0
    rw [hm,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hx,zero_dotProduct]
  · intro hx
    funext j
    have hj:Y.col j∈U:=by
      rw [←hY,Matrix.range_mulVecLin]
      exact subset_span ⟨j,rfl⟩
    exact hx _ hj

theorem vectorCodeRank_range (f:F→+*K) (C:Submodule K (Fin 9→K))
    (U:Submodule F (Fin 9→F)) (Y:Matrix (Fin 9) (Fin 9) F)
    (hY:LinearMap.range Y.mulVecLin=U) :
    vectorCodeRank f C U =
      finrank K (LinearMap.range (((Y.map f).transpose.mulVecLin).comp C.subtype)) := by
  let g := ((Y.map f).transpose.mulVecLin).comp C.subtype
  have hk : g.ker=(C⊓vectorOrthCode f U).comap C.subtype := by
    ext x
    rw [LinearMap.mem_ker]
    change (Y.map f).transpose.mulVecLin x.val=0 ↔ x.val∈C⊓vectorOrthCode f U
    rw [←LinearMap.mem_ker,vector_orth_ker f U Y hY,Submodule.mem_inf]
    exact ⟨fun h=>⟨x.property,h⟩,And.right⟩
  have hd := LinearMap.finrank_range_add_finrank_ker g
  rw [hk,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at hd
  unfold vectorCodeRank
  change _=finrank K g.range
  omega

theorem vectorCodeRank_matrix (f:F→+*K) (C:Submodule K (Fin 9→K))
    (A:Matrix (Fin 9) (Fin 9) K) (hA:LinearMap.range A.mulVecLin=C)
    (U:Submodule F (Fin 9→F)) :
    vectorCodeRank f C U=FulcherCoordinate.representedRank f A.row U := by
  obtain ⟨Y,hY⟩ := FulcherCoordinate.padded_matrix U
  change Matrix (Fin 9) (Fin 9) F at Y
  rw [vectorCodeRank_range f C U Y hY,FulcherCoordinate.representedRank_matrix f A.row U Y hY]
  let M := (Y.map f).transpose
  have hr : LinearMap.range (M.mulVecLin.comp C.subtype)=
      LinearMap.range (M.mulVecLin.comp A.mulVecLin) := by
    rw [LinearMap.range_comp,LinearMap.range_comp,hA,Submodule.range_subtype]
  change finrank K (LinearMap.range (M.mulVecLin.comp C.subtype))=
    (A.transpose * Y.map f).rank
  rw [hr,←Matrix.mulVecLin_mul,←Matrix.rank_transpose (A.transpose * Y.map f)]
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rfl

/-- Not even an extension-field vector rank-metric code can induce this q-rank. -/
theorem np_no_vector_code (f:F→+*K) (C:Submodule K (Fin 9→K)) :
    ¬(∀ U:Submodule F (Fin 9→F), vectorCodeRank f C U=npQRank U) := by
  intro h
  obtain ⟨A,hA⟩ := FulcherCoordinate.padded_matrix C
  change Matrix (Fin 9) (Fin 9) K at A
  apply np_no_scalar_rep f 9 A.row
  intro U
  rw [←vectorCodeRank_matrix f C A hA U]
  exact h U

#print axioms np_no_vector_code
end
end PureMulti
