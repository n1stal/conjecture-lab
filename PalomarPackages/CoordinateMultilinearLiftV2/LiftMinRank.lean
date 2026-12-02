module
public import MultiSolution
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

def liftRank (M:Matroid E)(U:Submodule F (E→F)):ℕ :=
  sInf (Set.range (fun S:Set E => mrank M S+gap U (coord (F:=F) S)))

theorem liftRank_le (M:Matroid E)(U:Submodule F (E→F))(S:Set E):
    liftRank M U≤mrank M S+gap U (coord (F:=F) S) := Nat.sInf_le ⟨S,rfl⟩

theorem liftRank_attains (M:Matroid E)(U:Submodule F (E→F)):
    ∃ S:Set E,liftRank M U=mrank M S+gap U (coord (F:=F) S) :=by
  have h:liftRank M U ∈ Set.range (fun S:Set E=>mrank M S+gap U (coord (F:=F) S)) :=
    Nat.sInf_mem ⟨_,∅,rfl⟩
  obtain ⟨S,hS⟩:=h
  exact ⟨S,hS.symm⟩

theorem coord_union (S T:Set E):
    coord (F:=F) (S∪T)=coord S⊔coord T:=by
  classical
  apply le_antisymm
  · intro x hx
    rw [coord,Pi.mem_spanSubset_iff] at hx
    let y:E→F:=fun e=>if e∈S then x e else 0
    let z:E→F:=fun e=>if e∈S then 0 else x e
    have hy:y∈coord (F:=F) S:=by
      rw [coord,Pi.mem_spanSubset_iff]
      intro i hi;simp [y,hi]
    have hz:z∈coord (F:=F) T:=by
      rw [coord,Pi.mem_spanSubset_iff]
      intro i hi
      by_cases hS:i∈S
      · simp [z,hS]
      · rw [show z i=x i from by simp [z,hS]]
        exact hx _ (by simp [hS,hi])
    exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,by ext e;by_cases h:e∈S<;>simp [y,z,h]⟩
  · exact sup_le (coord_mono subset_union_left) (coord_mono subset_union_right)

theorem gap_submodular (U V A B:Submodule F (E→F)):
    gap (U⊔V) (A⊔B)+gap (U⊓V) (A⊓B)≤gap U A+gap V B:=by
  have hJoin:(U⊓A)⊔(V⊓B)≤(U⊔V)⊓(A⊔B):=sup_le
    (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
    (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))
  have hEq:(U⊓A)⊓(V⊓B)=(U⊓V)⊓(A⊓B):=by ac_rfl
  have hDim:=Submodule.finrank_sup_add_finrank_inf_eq (U⊓A) (V⊓B)
  rw [hEq] at hDim
  have hMono:=Submodule.finrank_mono hJoin
  have hUV:=Submodule.finrank_sup_add_finrank_inf_eq U V
  have h1:=Submodule.finrank_mono (inf_le_left:U⊓A≤U)
  have h2:=Submodule.finrank_mono (inf_le_left:V⊓B≤V)
  have h3:=Submodule.finrank_mono (inf_le_left:(U⊔V)⊓(A⊔B)≤U⊔V)
  have h4:=Submodule.finrank_mono (inf_le_left:(U⊓V)⊓(A⊓B)≤U⊓V)
  unfold gap dim at *
  omega

theorem mrank_submodular (M:Matroid E)(S T:Set E):
    mrank M (S∪T)+mrank M (S∩T)≤mrank M S+mrank M T :=by
  have h:=M.eRk_submod S T
  have hf (X:Set E):M.eRk X≠⊤:=(M.isRkFinite_set X).eRk_lt_top.ne
  have h':=ENat.toNat_le_toNat h (ENat.add_lt_top.mpr ⟨(M.isRkFinite_set S).eRk_lt_top,(M.isRkFinite_set T).eRk_lt_top⟩).ne
  rw [ENat.toNat_add (hf (S∩T)) (hf (S∪T)),ENat.toNat_add (hf S) (hf T)] at h'
  unfold mrank
  omega

theorem coord_empty : coord (F:=F) (∅:Set E)=⊥:=by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rw [coord,Pi.mem_spanSubset_iff] at hx
  ext i;exact hx i (by simp)

theorem liftRank_qrank (M:Matroid E):QRank (liftRank (F:=F) M):=by
  constructor
  · intro U
    have h:=liftRank_le M U ∅
    rw [coord_empty,gap,inf_bot_eq] at h
    simpa [dim,mrank] using h
  · intro U V hUV
    obtain ⟨S,hS⟩:=liftRank_attains M V
    rw [hS]
    exact (liftRank_le M U S).trans (Nat.add_le_add_left (gap_mono _ hUV) _)
  · intro U V
    obtain ⟨S,hS⟩:=liftRank_attains M U
    obtain ⟨T,hT⟩:=liftRank_attains M V
    have h1:=liftRank_le M (U⊔V) (S∪T)
    have h2:=liftRank_le M (U⊓V) (S∩T)
    rw [coord_union] at h1
    rw [coord_inter] at h2
    have h3:=gap_submodular U V (coord (F:=F) S) (coord T)
    have h4:=mrank_submodular M S T
    rw [hS,hT]
    omega

theorem liftRank_coordinate (M:Matroid E)(S:Set E):
    liftRank (F:=F) M (coord S)=mrank M S:=by
  apply le_antisymm
  · have h:=liftRank_le M (coord (F:=F) S) S
    rwa [gap,inf_idem,Nat.sub_self,add_zero] at h
  · obtain ⟨T,hT⟩:=liftRank_attains M (coord (F:=F) S)
    rw [hT,gap,←coord_inter,coord_dim,coord_dim]
    exact mrank_le_card_gap M S T

#print axioms liftRank_qrank
#print axioms liftRank_coordinate
end
end CoordinateMulti
