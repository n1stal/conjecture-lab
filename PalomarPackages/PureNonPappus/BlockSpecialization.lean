module
public import BlockGeneric
public import FreeSpecialization
public import FreeBaseChange
@[expose] public section
namespace PureMulti
open Matrix MvPolynomial Set Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J B R:Type*} [Field K] [Fintype E] [Fintype J] [Fintype B] [Fintype R]
variable [DecidableEq E] [DecidableEq B]

def polyBlock (A:E→Matrix R B K)(Y:Matrix E J K):Matrix R (J×B) (MvPolynomial E K):=
  fun i jb=>∑e:E,C (A e i jb.2)*X e*C (Y e jb.1)

theorem polyBlock_eval {L:Type*}[Field L](f:K→+*L)(t:E→L)(A:E→Matrix R B K)(Y:Matrix E J K):
    (polyBlock A Y).map (eval₂Hom f t)=blockMatrix (fun e=>(A e).map f) (Y.map f) t := by
  ext i jb
  change eval₂Hom f t (∑e:E,C (A e i jb.2)*X e*C (Y e jb.1))= _
  simp [blockMatrix]

theorem block_specialization_family {I:Type*}[Fintype I]
    (A:E→Matrix R B K)(Y:I→Matrix E J K)(S:I→Finset E)
    (hA:∀i,(blockCols A (S i)).rank=(S i).card*Fintype.card B)
    (hY:∀i,((Y i).submatrix (Subtype.val:↥(S i)→E) id).rank=(S i).card):
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃t:E→T,∀ i,(S i).card*Fintype.card B≤
        (blockMatrix (fun e=>(A e).map (algebraMap K T)) ((Y i).map (algebraMap K T)) t).rank := by
  obtain ⟨T,hT,t,ht⟩:=QFreeProduct.finite_matrix_rank_specialization
    (fun i=>polyBlock A (Y i)) (fun i=>(S i).card*Fintype.card B) (fun i=>by
      refine ⟨fun e=>if e∈S i then 1 else 0,?_⟩
      have h:=polyBlock_eval (RingHom.id K) (fun e=>if e∈S i then 1 else 0) A (Y i)
      change _ ≤ ((polyBlock A (Y i)).map (eval₂Hom (RingHom.id K) (fun e=>if e∈S i then 1 else 0))).rank
      rw [h]
      simpa using block_rank_lower_indicator A (Y i) (S i) (hA i) (hY i))
  refine ⟨T,hT,t,?_⟩
  intro i
  have h:=ht i
  rw [polyBlock_eval] at h
  exact h

abbrev GoodIndex (A:E→Matrix R B K) (J:Type*) [Fintype J] :=
  {p:Matrix E J K × Finset E //
    (blockCols A p.2).rank=p.2.card*Fintype.card B ∧
    (p.1.submatrix (Subtype.val:↥p.2→E) id).rank=p.2.card}

theorem block_specialization [Fintype K](A:E→Matrix R B K):
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃ t:E→T,∀(Y:Matrix E J K)(S:Finset E),
        (blockCols A S).rank=S.card*Fintype.card B →
        (Y.submatrix (Subtype.val:↥S→E) id).rank=S.card→
        S.card*Fintype.card B ≤ (blockMatrix (fun e=>(A e).map (algebraMap K T)) (Y.map (algebraMap K T)) t).rank := by
  let Y:GoodIndex A J→Matrix E J K:=fun p=>p.val.1
  let S:GoodIndex A J→Finset E:=fun p=>p.val.2
  obtain ⟨T,hT,t,ht⟩:=block_specialization_family A Y S (fun p=>p.property.1) (fun p=>p.property.2)
  refine ⟨T,hT,t,?_⟩
  intro Y' S' hA hY
  exact ht ⟨(Y',S'),hA,hY⟩

theorem generic_rank_map {L C:Type*}[Field L][Fintype C](f:K→+*L)(A:Matrix R C K): (A.map f).rank=A.rank := by
  classical
  have h:=RecskiRank.map_rank_eq f A.col Set.univ
  unfold RecskiRank.vrank at h
  rw [Set.image_univ,Set.image_univ] at h
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  exact h

theorem block_rank_cut_map {L:Type*}[Field L](f:K→+*L)(A:E→Matrix R B K)(Y:Matrix E J K)(t:E→L)(S:Finset E):
    (blockMatrix (fun e=>(A e).map f) (Y.map f) t).rank≤
      (blockCols A S).rank+Fintype.card B*(Y.submatrix (Subtype.val:↥Sᶜ→E) id).rank := by
  have h:=block_rank_cut (fun e=>(A e).map f) (Y.map f) t S
  change _ ≤ ((blockCols A S).map f).rank+Fintype.card B*((Y.submatrix (Subtype.val:↥Sᶜ→E) id).map f).rank at h
  rwa [generic_rank_map,generic_rank_map] at h
#print axioms block_specialization
#print axioms block_rank_cut_map
end
end PureMulti
