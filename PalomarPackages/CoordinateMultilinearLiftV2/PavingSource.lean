module
public import VamosGeometry
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E R B:Type*} [hF:Field F] [hE:Fintype E] [hDE:DecidableEq E]
variable [hR:Fintype R] [hB:Fintype B] [hDB:DecidableEq B]

def pavingRank (k:ℕ)(H:Finset (Finset E))(S:Finset E):ℕ :=
  if S∈H then k-1 else min k S.card

def qPavingRank (k:ℕ)(H:Finset (Finset E))(U:Submodule F (E→F)):ℕ :=
  if ∃ S∈H,U=coord (F:=F) (S:Set E) then k-1 else min k (finrank F U)

theorem qPaving_coordinate (k:ℕ)(H:Finset (Finset E))(S:Finset E):
    qPavingRank (F:=F) k H (coord (F:=F) (S:Set E))=pavingRank k H S:=by
  have he:(∃T∈H,coord (F:=F) (S:Set E)=coord (F:=F) (T:Set E)) ↔ S∈H:=by
    constructor
    · rintro ⟨T,hT,hST⟩
      have heq:(S:Set E)=(T:Set E):=by
        ext e
        constructor <;> intro h
        · have hx:Pi.single e (1:F)∈coord (F:=F) (S:Set E):=by
            simp [coord,Pi.mem_spanSubset_iff,Pi.single_apply]
            intro i hi he; subst i; exact hi h
          rw [hST,coord,Pi.mem_spanSubset_iff] at hx
          by_contra hn
          simpa using hx e hn
        · have hx:Pi.single e (1:F)∈coord (F:=F) (T:Set E):=by
            simp [coord,Pi.mem_spanSubset_iff,Pi.single_apply]
            intro i hi he; subst i; exact hi h
          rw [←hST,coord,Pi.mem_spanSubset_iff] at hx
          by_contra hn
          simpa using hx e hn
      exact (Finset.coe_injective heq) ▸ hT
    · intro h; exact ⟨S,h,rfl⟩
  unfold qPavingRank pavingRank
  by_cases hs:S∈H
  · rw [ite_eq_left (he.mpr hs),ite_eq_left hs]
  · rw [ite_eq_right (fun h=>hs (he.mp h)),ite_eq_right hs]
    congr 1
    exact (coord_dim (F:=F) (S:Set E)).trans (Set.ncard_coe_finset S)

def blockSpace (A:E→Matrix R B F)(e:E):Submodule F (R→F):=span F (Set.range (A e).col)

def familySpace (A:E→Matrix R B F)(S:Finset E):Submodule F (R→F):=S.sup (blockSpace A)

theorem block_rank_space (A:E→Matrix R B F)(S:Finset E):
    (blockCols A S).rank=finrank F (familySpace A S):=by
  rw [Matrix.rank_eq_finrank_span_cols]
  have he:span F (Set.range (blockCols A S).col)=familySpace A S:=by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨⟨e,b⟩,rfl⟩
      exact (Finset.le_sup (f:=blockSpace A) e.property) (subset_span ⟨b,rfl⟩)
    · apply Finset.sup_le
      intro e he
      apply span_le.mpr
      rintro _ ⟨b,rfl⟩
      exact subset_span ⟨(⟨e,he⟩,b),rfl⟩
  rw [he]

theorem familySpace_union (A:E→Matrix R B F)(S T:Finset E):
    familySpace A (S∪T)=familySpace A S⊔familySpace A T:=by
  simp [familySpace,Finset.sup_union]

theorem familySpace_single (A:E→Matrix R B F)(e:E):
    familySpace A {e}=blockSpace A e :=by simp [familySpace]

theorem paving_block_space_rank {m k:ℕ}(H:Finset (Finset E))
    (C:Submodule F (Matrix E (Fin m) F))
    (hC:∀U:Submodule F (E→F),matrixCodeRank C U=m*qPavingRank k H U)(S:Finset E):
    finrank F (familySpace (codeColumns C) S)=m*pavingRank k H S :=by
  rw [←block_rank_space,code_block_rank,hC,qPaving_coordinate]

#print axioms paving_block_space_rank
end
end CoordinateMulti
