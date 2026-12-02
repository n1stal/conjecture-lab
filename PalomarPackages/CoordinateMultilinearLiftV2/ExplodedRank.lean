module
public import FiberLevels
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti
set_option linter.unusedSectionVars false
variable {E B R K:Type*} [hE:Fintype E] [hDE:DecidableEq E] [hB:Fintype B] [hDB:DecidableEq B]
variable [hR:Fintype R] [hK:Field K]

def explodedCols (A:E→Matrix R B K)(p:E×B):R→K := fun i=>A p.1 i p.2

def BlockRepresents (M:Matroid E)(A:E→Matrix R B K):Prop:=
  M.E=Set.univ ∧ ∀S:Finset E,(blockCols A S).rank=Fintype.card B*nrank M (S:Set E)

theorem full_blocks_indep {M:Matroid E}{A:E→Matrix R B K}(hA:BlockRepresents M A)
    (I:Finset E)(hI:M.Indep (I:Set E)):
    LinearIndependent K (fun p:↥I×B=>explodedCols A (p.1.val,p.2)) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  rw [Set.finrank]
  change Fintype.card (↥I×B)=finrank K (span K (Set.range (blockCols A I).col))
  rw [←Matrix.rank_eq_finrank_span_cols (blockCols A I)]
  rw [hA.2 I,nrank_indep hI,Fintype.card_prod,Fintype.card_coe,Set.ncard_coe_finset,Nat.mul_comm]

theorem selected_block_rank (M:Matroid E)(A:E→Matrix R B K)(hA:BlockRepresents M A)
    (I:Finset E)(hI:M.Indep (I:Set E))(X:Finset (E×B)):
    (X.filter (fun p=>p.1∈I)).card ≤ RecskiRank.vrank (K:=K) (explodedCols A) (X:Set (E×B)) := by
  classical
  let J := X.filter (fun p=>p.1∈I)
  let f:↥J→↥I×B:=fun p=> (⟨p.val.1,(Finset.mem_filter.mp p.property).2⟩,p.val.2)
  have hf:Function.Injective f:=by
    intro p q h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z:↥I×B=>z.1.val) h) (congrArg (fun z:↥I×B=>z.2) h)
  have hli:LinearIndependent K (fun p:↥J=>explodedCols A p.val):=(full_blocks_indep hA I hI).comp f hf
  have hcard:=linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Fintype.card_coe,Set.finrank] at hcard
  have hsub: Set.range (fun p:↥J=>explodedCols A p.val)⊆explodedCols A '' (X:Set (E×B)):=by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.val,(Finset.mem_filter.mp p.property).1,rfl⟩
  rw [hcard]
  exact Submodule.finrank_mono (Submodule.span_mono hsub)

theorem exploded_rank_levels (M:Matroid E)(A:E→Matrix R B K)(hA:BlockRepresents M A)
    (X:Finset (E×B)):
    ∑j∈Finset.range (Fintype.card B),nrank M (level X j) ≤
      RecskiRank.vrank (K:=K) (explodedCols A) (X:Set (E×B)) := by
  classical
  obtain ⟨I,hI,hlev⟩:=nested_basis M hA.1 (level X) (level_anti X) (Fintype.card B)
  have h := selected_block_rank M A hA I.toFinset (by simpa using hI.indep) X
  have he: ∑j∈Finset.range (Fintype.card B),nrank M (level X j) =
      ∑j∈Finset.range (Fintype.card B),(I.toFinset.filter (fun e=>j<fiberCard X e)).card := by
    apply Finset.sum_congr rfl
    intro j hj
    have hh:=basis_ncard_rank M (hlev j (Finset.mem_range.mp hj))
    rw [←hh]
    rw [←Set.ncard_coe_finset]
    congr 1
    ext e
    simp [level]
  rw [he,layer_count]
  exact h

#print axioms exploded_rank_levels
end
end CoordinateMulti
