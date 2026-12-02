module
public import Intersection
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.StdBasis
@[expose] public section
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule Matrix
set_option linter.unusedSectionVars false
variable {E J F:Type*}[Fintype E][DecidableEq E][Fintype J][DecidableEq J][Field F]

def coordProjection (U:Submodule F (E→F))(S:Set E):U→ₗ[F] (↥(Sᶜ)→F) :=
  LinearMap.pi fun i:↥(Sᶜ)=>(LinearMap.proj (R:=F) (φ:=fun _:E=>F) i.val).comp U.subtype

theorem projection_ker (U:Submodule F (E→F))(S:Set E):
    (coordProjection U S).ker = (U⊓Pi.spanSubset F S).comap U.subtype := by
  ext x
  rw [LinearMap.mem_ker]
  change (fun i:↥(Sᶜ)=>x.val i.val)=0 ↔ (x.val∈U⊓Pi.spanSubset F S)
  rw [Submodule.mem_inf,Pi.mem_spanSubset_iff]
  simp only [x.property,true_and]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i.val i.property

theorem projection_dim (U:Submodule F (E→F))(S:Set E):
    finrank F (LinearMap.range (coordProjection U S))=
      finrank F U-finrank F ↥(U⊓Pi.spanSubset F S) := by
  have h:=LinearMap.finrank_range_add_finrank_ker (coordProjection U S)
  rw [projection_ker,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h
  omega

theorem row_projection_rank (Y:Matrix E J F)(U:Submodule F (E→F))
    (hY:LinearMap.range Y.mulVecLin=U)(S:Set E):
    RecskiRank.vrank (K:=F) Y Sᶜ=finrank F U-finrank F ↥(U⊓Pi.spanSubset F S) := by
  classical
  let : Fintype ↥(Sᶜ) := Fintype.ofFinite _
  let Z:Matrix ↥(Sᶜ) J F := Y.submatrix Subtype.val id
  have hz:range Z.row=Y '' Sᶜ := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hr:LinearMap.range Z.mulVecLin=LinearMap.range (coordProjection U S):=by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      have hu:Y.mulVecLin u∈U:=hY ▸ LinearMap.mem_range_self _ _
      refine ⟨⟨Y.mulVecLin u,hu⟩,?_⟩
      rfl
    · rintro ⟨u,rfl⟩
      have hu:u.val∈LinearMap.range Y.mulVecLin:=hY.symm ▸ u.property
      obtain ⟨w,hw⟩:=hu
      refine ⟨w,?_⟩
      ext i
      change Y.mulVecLin w i.val = u.val i.val
      rw [hw]
  change finrank F (span F (Y '' Sᶜ))=_
  rw [←hz,←Matrix.rank_eq_finrank_span_row]
  change finrank F (LinearMap.range Z.mulVecLin)=_
  rw [hr,projection_dim]

theorem padded_matrix (U:Submodule F (E→F)):
    ∃Y:Matrix E (Fin (Fintype.card E)) F,LinearMap.range Y.mulVecLin=U := by
  classical
  let d:=finrank F U
  let b:=Module.finBasis F U
  have hd:d≤Fintype.card E:=by
    have h:=Submodule.finrank_le U
    simpa [d,Module.finrank_fintype_fun_eq_card] using h
  let Y:Matrix E (Fin (Fintype.card E)) F:= fun i j=>if hj:j.val<d then (b ⟨j.val,hj⟩).val i else 0
  refine ⟨Y,?_⟩
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj:j.val<d
    · have hcol:Y.col j=(b ⟨j.val,hj⟩).val:=by ext i; change Y i j = _; simp [Y,hj]
      rw [hcol]
      exact (b _).property
    · have hcol:Y.col j=0:=by ext i; change Y i j = _; simp [Y,hj]
      rw [hcol]
      exact U.zero_mem
  · intro x hx
    let u:U:=⟨x,hx⟩
    have he:∑j:Fin d,(b.repr u j) • (b j).val=x:=by
      have h:=congrArg U.subtype (b.sum_repr u)
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    rw [←he]
    apply Submodule.sum_mem
    intro j _
    apply smul_mem
    apply subset_span
    refine ⟨⟨j.val,j.isLt.trans_le hd⟩,?_⟩
    ext i
    change Y i ⟨j.val,j.isLt.trans_le hd⟩=(b j).val i
    simp [Y,j.isLt]

#print axioms row_projection_rank
#print axioms padded_matrix
end
end FulcherCoordinate
