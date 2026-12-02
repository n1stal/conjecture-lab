module
public import NPPivots
public import RowProjection
public import RankFlag
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {F:Type*} [hFieldF:Field F]

def coordSpace (S:Finset (Fin 9)):Submodule F (Fin 9→F):=Pi.spanSubset F (S:Set (Fin 9))

def badSpace (U:Submodule F (Fin 9→F)):Prop:=∃ S:Finset (Fin 9),npBad S∧U=coordSpace S

def npQRank (U:Submodule F (Fin 9→F)):ℕ:=if badSpace U then 2 else min (finrank F U) 3

theorem coord_dim (S:Finset (Fin 9)):finrank F (coordSpace (F:=F) S)=S.card:=by
  unfold coordSpace
  rw [Pi.dim_spanSubset]
  simp

theorem coord_injective : Function.Injective (coordSpace (F:=F)) := by
  intro S T h
  apply Finset.ext
  intro i
  have mem_iff (U:Finset (Fin 9)):Pi.single i (1:F) ∈ coordSpace U ↔ i∈U:=by
    constructor
    · intro hm
      by_contra hn
      have h0:=Pi.mem_spanSubset_iff.mp hm i hn
      simp at h0
    · intro hi
      apply Pi.mem_spanSubset_iff.mpr
      intro j hj
      have hne:j≠i:=fun H=>hj (H.symm ▸ hi)
      simp [hne]
  rw [←mem_iff S,h,mem_iff T]

theorem npQRank_coord (S:Finset (Fin 9)):npQRank (coordSpace (F:=F) S)=npRank S:=by
  classical
  have hb:badSpace (coordSpace (F:=F) S)↔npBad S:=by
    constructor
    · rintro ⟨T,hT,h⟩
      exact (coord_injective h).symm ▸ hT
    · intro h
      exact ⟨S,h,rfl⟩
  unfold npQRank npRank
  rw [coord_dim]
  simp only [hb]

theorem badSpace_dim {U:Submodule F (Fin 9→F)}(h:badSpace U):finrank F U=3:=by
  obtain ⟨S,hS,rfl⟩:=h
  rw [coord_dim,npBad_card hS]

theorem npQRank_le (U:Submodule F (Fin 9→F)):npQRank U≤finrank F U ∧ npQRank U≤3 := by
  unfold npQRank
  split
  · have :=badSpace_dim (F:=F) ‹badSpace U›
    omega
  · omega

theorem npQRank_top : npQRank (⊤:Submodule F (Fin 9→F))=3:=by
  have h:finrank F (⊤:Submodule F (Fin 9→F))=9:=by simp
  have hn:¬badSpace (⊤:Submodule F (Fin 9→F)):=fun H=>by have:=badSpace_dim H;omega
  simp [npQRank,hn,h]

theorem coord_inter (S T:Finset (Fin 9)):coordSpace (F:=F) S⊓coordSpace T=coordSpace (S∩T):=by
  ext x
  simp only [Submodule.mem_inf,coordSpace,Pi.mem_spanSubset_iff,Finset.coe_inter,Set.mem_inter_iff,not_and_or]
  constructor
  · rintro ⟨hS,hT⟩ i (h|h)
    · exact hS i h
    · exact hT i h
  · intro h
    exact ⟨fun i hi=>h i (Or.inl hi),fun i hi=>h i (Or.inr hi)⟩

theorem bad_inter_dim {U V:Submodule F (Fin 9→F)}(hU:badSpace U)(hV:badSpace V)(hn:U≠V):
    finrank F ↥(U⊓V)≤1:=by
  obtain ⟨S,hS,rfl⟩:=hU
  obtain ⟨T,hT,rfl⟩:=hV
  rw [coord_inter,coord_dim]
  exact npBad_inter hS hT (fun h=>hn (congrArg coordSpace h))

theorem bad_rows_zero {J:Type*}[Fintype J](Y:Matrix (Fin 9) J F)(U:Submodule F (Fin 9→F))
    (hY:LinearMap.range Y.mulVecLin=U)(S:Finset (Fin 9))(h:U≤coordSpace S):
    ∀ i∉S,Y.row i=0 := by
  intro i hi
  ext j
  have hm:Y.col j∈U:=by
    rw [←hY,Matrix.range_mulVecLin]
    exact subset_span ⟨j,rfl⟩
  exact Pi.mem_spanSubset_iff.mp (h hm) i hi

theorem bad_rows_le {J:Type*}[Fintype J](Y:Matrix (Fin 9) J F)(U:Submodule F (Fin 9→F))
    (hY:LinearMap.range Y.mulVecLin=U)(S:Finset (Fin 9))(h:∀ i∉S,Y.row i=0):U≤coordSpace S:=by
  rw [←hY,Matrix.range_mulVecLin]
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Pi.mem_spanSubset_iff.mpr
  intro i hi
  exact congrFun (h i hi) j

theorem np_pivots {J:Type*}[Fintype J][DecidableEq J](Y:Matrix (Fin 9) J F)(U:Submodule F (Fin 9→F))
    (hY:LinearMap.range Y.mulVecLin=U):
    ∃ S:Finset (Fin 9), S.card=npQRank U ∧ ¬npBad S ∧
      (Y.submatrix (fun i:↥S=>i.val) id).rank=npQRank U:=by
  have hr:Y.rank=finrank F U:=by
    rw [←hY]
    rfl
  obtain ⟨h1,h2⟩:=npQRank_le U
  apply np_good_rows Y (npQRank U) (hr.symm ▸ h1) h2
  intro S hS hk
  by_contra! hz
  have hle:U≤coordSpace S:=bad_rows_le Y U hY S hz
  have hd:finrank F (coordSpace (F:=F) S)=3:=by rw [coord_dim,npBad_card hS]
  have heq:U=coordSpace S:=Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hb:badSpace U:=⟨S,hS,heq⟩
  simp [npQRank,hb] at hk

#print axioms np_pivots
end
end PureMulti
