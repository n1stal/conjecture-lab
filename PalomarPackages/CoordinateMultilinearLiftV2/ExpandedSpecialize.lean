module
public import ExpandedCut
public import BlockSpecialization
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F K E:Type*} [Field F] [Field K] [Fintype E] [DecidableEq E]
variable {m r:ℕ}

def flatRows (Y:Matrix E (Fin (Fintype.card E)) K)(p:E×Fin m):
    Fin (Fintype.card (Fin (Fintype.card E)×Fin m))→K :=
  fun j => explodedCols (rowBlocks (B:=Fin m) Y) p ((Fintype.equivFin _).symm j)

theorem flatRows_rank (Y:Matrix E (Fin (Fintype.card E)) K)(X:Set (E×Fin m)):
    RecskiRank.vrank (K:=K) (flatRows Y) X=
      RecskiRank.vrank (K:=K) (explodedCols (rowBlocks (B:=Fin m) Y)) X := by
  classical
  let ef:=Fintype.equivFin (Fin (Fintype.card E)×Fin m)
  let e:(Fin (Fintype.card E)×Fin m→K) ≃ₗ[K] (Fin (Fintype.card (Fin (Fintype.card E)×Fin m))→K) :=
    LinearEquiv.funCongrLeft K K ef.symm
  unfold RecskiRank.vrank
  have hmap:span K (flatRows Y '' X)=(span K (explodedCols (rowBlocks (B:=Fin m) Y) '' X)).map e.toLinearMap:=by
    rw [Submodule.map_span]
    congr 1
    rw [Set.image_image]
    rfl
  rw [hmap]
  exact (LinearEquiv.finrank_eq (e.submoduleMap _)).symm

theorem expanded_common (M:Matroid E)(A:E→Matrix (Fin r) (Fin m) K)(hA:BlockRepresents M A)
    (Y:Matrix E (Fin (Fintype.card E)) K)(k:ℕ)
    (hk:∀ S:Set E,k≤nrank M S+RecskiRank.vrank (K:=K) Y.row Sᶜ):
    ∃ S:Finset (E×Fin m),m*k≤S.card∧
      LinearIndependent K (fun p:↥S=>explodedCols A p.val)∧
      LinearIndependent K (fun p:↥S=>flatRows Y p.val) := by
  classical
  let N:=Recski.vecMatroid (K:=K) Y.row
  have hN:DeterminantalKneser.MatrixRepresents N Y.row:=Recski.vecMatroid_rep _
  have hk':∀ S:Set E,k≤nrank M S+nrank N Sᶜ:=by
    intro S
    have he:nrank N Sᶜ=RecskiRank.vrank (K:=K) Y.row Sᶜ:=DeterminantalKneser.rank_eq_span N Y.row hN _
    rw [he]
    exact hk S
  let A0:=Recski.vecMatroid (K:=K) (explodedCols A)
  let B0:=Recski.vecMatroid (K:=K) (flatRows (m:=m) Y)
  have hA0:DeterminantalKneser.MatrixRepresents A0 (explodedCols A):=Recski.vecMatroid_rep _
  have hB0:DeterminantalKneser.MatrixRepresents B0 (flatRows (m:=m) Y):=Recski.vecMatroid_rep _
  have hCut:∀ X:Set (E×Fin m),m*k≤nrank A0 X+nrank B0 Xᶜ:=by
    intro X
    rw [show nrank A0 X=RecskiRank.vrank (K:=K) (explodedCols A) X from DeterminantalKneser.rank_eq_span _ _ hA0 _,
      show nrank B0 Xᶜ=RecskiRank.vrank (K:=K) (flatRows Y) Xᶜ from DeterminantalKneser.rank_eq_span _ _ hB0 _,
      flatRows_rank]
    have hh:=exploded_cut_rank M N A (rowBlocks (B:=Fin m) Y) hA (row_block_rep (B:=Fin m) Y) k hk' X.toFinset
    simpa only [Fintype.card_fin,Set.coe_toFinset] using hh
  obtain ⟨X,hX,hXA,hXB⟩:=common_indep_large A0 B0 (explodedCols A) (flatRows Y) hA0 hB0 (m*k) hCut
  refine ⟨X.toFinset,?_,?_,?_⟩
  · rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
    exact hX
  · have h:LinearIndepOn K (explodedCols A) X:=(hA0.2 X).mp hXA
    rw [←Set.coe_toFinset X] at h
    exact h
  · have h:LinearIndepOn K (flatRows Y) X:=(hB0.2 X).mp hXB
    rw [←Set.coe_toFinset X] at h
    exact h

#print axioms expanded_common
end
end CoordinateMulti
