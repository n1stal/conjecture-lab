module
public import GeneralBlockSpecialize
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {F K E:Type*} [Field F] [Field K] [Fintype E] [DecidableEq E]
variable {m r:ℕ}

theorem coordinate_blocks_specialize [Fintype K]
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M)
    (f:F→+*K)(A:E→Matrix (Fin r) (Fin m) K)(hA:BlockRepresents M A):
    ∃ T:IntermediateField K (AlgebraicClosure K),FiniteDimensional K T ∧
      ∃t:E×Fin m→T,∀ (U:Submodule F (E→F)) (Y:Matrix E (Fin (Fintype.card E)) F),
      LinearMap.range Y.mulVecLin=U→
      (blockMatrix (scaledBlocks (algebraMap K T) A t)
        (Y.map ((algebraMap K T).comp f)) (fun _=>1)).rank=m*rQ U :=by
  classical
  obtain ⟨T,hT,t,_,ht⟩:=diagonal_specialization (explodedCols A)
    (Fintype.card (Fin (Fintype.card E)×Fin m))
  refine ⟨T,hT,t,?_⟩
  intro U Y hY
  let g:K→+*T:=algebraMap K T
  apply le_antisymm
  · exact rank_bound_from_blocks rQ hr M hc f g A hA t U Y hY
  · have hk:∀ S:Set E,rQ U≤nrank M S+RecskiRank.vrank (K:=K) (Y.map f).row Sᶜ:=by
      intro S
      have h:RecskiRank.vrank (K:=K) (Y.map f).row Sᶜ=
          finrank F U-finrank F ↥(U⊓coord S):=by
        change RecskiRank.vrank (K:=K) (fun e j=>f (Y e j)) Sᶜ=_
        rw [RecskiRank.map_rank_eq f Y,row_projection_rank Y U hY S]
        rfl
      rw [h]
      exact (coordinate_reconstruction rQ hr M hc U).2 S
    obtain ⟨I,hI,hIA,hIY⟩:=expanded_common M A hA (Y.map f) (rQ U) hk
    have hh:=ht (flatRows (m:=m) (Y.map f)) I hIA hIY
    rw [diagonal_block_rank] at hh
    have he:(Y.map f).map g=Y.map (g.comp f):=by ext i j;rfl
    change I.card≤(blockMatrix (scaledBlocks g A t) ((Y.map f).map g) (fun _=>1)).rank at hh
    rw [he] at hh
    exact hI.trans hh

theorem matrix_code_from_blocks [Finite F] [Fintype K]
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M)
    (f:F→+*K)(A:E→Matrix (Fin r) (Fin m) K)(hA:BlockRepresents M A)(hm:0<m):
    ∃ w:ℕ,0<w∧∃ C:Submodule F (Matrix E (Fin w) F),
      ∀U:Submodule F (E→F),matrixCodeRank C U=w*rQ U :=by
  classical
  obtain ⟨T,hT,t,ht⟩:=coordinate_blocks_specialize rQ hr M hc f A hA
  let :FiniteDimensional K T:=hT
  let :Finite T:=Module.finite_of_finite K
  let fT:F→+*T:=(algebraMap K T).comp f
  let :Algebra F T:=fT.toAlgebra
  let :Module F T:=Algebra.toModule
  let :FiniteDimensional F T:=Module.Finite.of_finite
  let w:=finrank F (Fin m→T)
  have hw:w=m*finrank F T:=by rw [show w=finrank F (Fin m→T) from rfl,Module.finrank_pi_fintype];simp
  let h:(Fin m→T)≃ₗ[F](Fin w→F):=(Module.finBasis F (Fin m→T)).equivFun
  let A':E→Matrix (Fin r) (Fin m) T:=scaledBlocks (algebraMap K T) A t
  refine ⟨w,by rw [hw];exact Nat.mul_pos hm Module.finrank_pos, matrixCode h A',?_⟩
  intro U
  obtain ⟨Y,hY⟩:=padded_matrix U
  rw [matrixCode_rank_eq h A' Y U hY,hw]
  have hh:=ht U Y hY
  change (blockMatrix A' (Y.map (algebraMap F T)) (fun _=>1)).rank=m*rQ U at hh
  rw [hh]
  ring

#print axioms matrix_code_from_blocks
end
end CoordinateMulti
