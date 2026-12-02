module
public import GeneralSpecialization
public import CoordinateFidelity
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [Field F] [Fintype E] [DecidableEq E]
variable {m:ℕ}

def codeColumns (C:Submodule F (Matrix E (Fin m) F)):
    E→Matrix (Fin (finrank F C)) (Fin m) F :=
  fun e i b => (Module.finBasis F C i).val e b

theorem generator_of_code (C:Submodule F (Matrix E (Fin m) F)):
    matrixCode (LinearEquiv.refl F (Fin m→F)) (codeColumns C)=C :=by
  let B:=Module.finBasis F C
  have h:∀z:Fin (finrank F C)→F,
      fieldGenerator (codeColumns C) z = (∑i:Fin (finrank F C),z i • B i).val:=by
    intro z
    ext e b
    change (∑i:Fin (finrank F C), (B i).val e b*z i)=((∑i:Fin (finrank F C),z i • B i):C).val e b
    rw [Submodule.coe_sum]
    simp [mul_comm]
  ext N
  constructor
  · rintro ⟨z,hz⟩
    change fieldGenerator (codeColumns C) z = N at hz
    rw [h] at hz
    rw [←hz]
    exact (∑i:Fin (finrank F C),z i • B i).property
  · intro hN
    let x:C:=⟨N,hN⟩
    refine ⟨B.repr x,?_⟩
    change fieldGenerator (codeColumns C) (B.repr x)=N
    rw [h,B.sum_repr]

def coordMatrix (S:Finset E):Matrix E ↥S F := fun e s=>if e=s.val then 1 else 0

theorem coordMatrix_range (S:Finset E):
    (coordMatrix (F:=F) S).mulVecLin.range=coord (F:=F) (S:Set E) :=by
  rw [Matrix.range_mulVecLin,coord_eq_span_axes]
  congr 1
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨s.val,s.property,?_⟩
    ext i
    simp [coordMatrix,Matrix.col,Pi.single_apply]
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨s,hs⟩,?_⟩
    ext i
    simp [coordMatrix,Matrix.col,Pi.single_apply,eq_comm]

theorem coord_restrict_blocks (A:E→Matrix (Fin r) (Fin m) F)(S:Finset E):
    blockMatrix A (coordMatrix (F:=F) S) (fun _=>1)=blockCols A S :=by
  ext i sb
  simp [blockMatrix,coordMatrix,blockCols,mul_ite]

theorem code_block_rank (C:Submodule F (Matrix E (Fin m) F))(S:Finset E):
    (blockCols (codeColumns C) S).rank=matrixCodeRank C (coord (F:=F) (S:Set E)) :=by
  have h:=matrixCode_rank_eq (LinearEquiv.refl F (Fin m→F)) (codeColumns C)
    (coordMatrix S) (coord (F:=F) (S:Set E)) (coordMatrix_range S)
  rw [generator_of_code] at h
  rw [Module.finrank_self,one_mul] at h
  have hm:(coordMatrix (F:=F) S).map (algebraMap F F)=coordMatrix S:=by ext i j;simp
  rw [hm,coord_restrict_blocks] at h
  exact h.symm

theorem block_rep_from_code
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M)
    (C:Submodule F (Matrix E (Fin m) F))
    (hC:∀U:Submodule F (E→F),matrixCodeRank C U=m*rQ U):
    BlockRepresents M (codeColumns C) :=by
  refine ⟨hc.1,?_⟩
  intro S
  rw [code_block_rank,hC,correspond_bound rQ hr M hc,Fintype.card_fin]
  rfl

#print axioms block_rep_from_code
end
end CoordinateMulti
