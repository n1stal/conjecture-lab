module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
namespace PureMulti
open Matrix Module Submodule Set Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J B:Type*} [Field K] [Fintype E] [Fintype J] [Fintype B]
variable [DecidableEq E] [DecidableEq B]

def blockRows (Y:Matrix E J K)(S:Finset E) : Matrix (↥S×B) (J×B) K :=
  fun eb jb=>if eb.2=jb.2 then Y eb.1 jb.1 else 0

theorem blockRows_mulVec (Y:Matrix E J K)(S:Finset E)(x:J×B→K)(e:↥S)(b:B):
    (blockRows (B:=B) Y S).mulVec x (e,b)=
      (Y.submatrix (Subtype.val:↥S→E) id).mulVec (fun j=>x (j,b)) e:=by
  simp only [Matrix.mulVec, dotProduct,blockRows,Matrix.submatrix_apply,id_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul]

def blockRowRangeMap (Y:Matrix E J K)(S:Finset E) :
    (blockRows (B:=B) Y S).mulVecLin.range →ₗ[K]
      (B→(Y.submatrix (Subtype.val:↥S→E) id).mulVecLin.range) where
  toFun z b:=⟨fun e=>z.val (e,b),by
    obtain ⟨x,hx⟩:=z.property
    refine ⟨fun j=>x (j,b),?_⟩
    funext e
    change (Y.submatrix (Subtype.val:↥S→E) id).mulVec (fun j=>x (j,b)) e = z.val (e,b)
    rw [←blockRows_mulVec (B:=B) Y S x e b]
    exact congrFun hx (e,b)⟩
  map_add' x y:=by ext b e; rfl
  map_smul' a x:=by ext b e; rfl

theorem blockRowRangeMap_injective (Y:Matrix E J K)(S:Finset E) :
    Function.Injective (blockRowRangeMap (B:=B) Y S):=by
  intro x y h
  apply Subtype.ext
  funext eb
  have hh:=congrFun (congrArg Subtype.val (congrFun h eb.2)) eb.1
  exact hh

theorem blockRowRangeMap_surjective (Y:Matrix E J K)(S:Finset E) :
    Function.Surjective (blockRowRangeMap (B:=B) Y S):=by
  intro z
  choose f hf using fun b=>(z b).property
  let x:J×B→K:=fun p=>f p.2 p.1
  refine ⟨⟨_,⟨x,rfl⟩⟩,?_⟩
  funext b
  apply Subtype.ext
  funext e
  change (blockRows (B:=B) Y S).mulVec x (e,b)=(z b).val e
  rw [blockRows_mulVec]
  exact congrFun (hf b) e

theorem blockRows_rank (Y:Matrix E J K)(S:Finset E) :
    (blockRows (B:=B) Y S).rank=Fintype.card B*(Y.submatrix (Subtype.val:↥S→E) id).rank := by
  rw [Matrix.rank,Matrix.rank]
  have h:finrank K (blockRows (B:=B) Y S).mulVecLin.range =
      finrank K (B→(Y.submatrix (Subtype.val:↥S→E) id).mulVecLin.range):=
      (LinearEquiv.ofBijective (blockRowRangeMap Y S) ⟨blockRowRangeMap_injective Y S,blockRowRangeMap_surjective Y S⟩).finrank_eq
  rw [h,Module.finrank_pi_fintype]
  simp
#print axioms blockRows_rank
end
end PureMulti
