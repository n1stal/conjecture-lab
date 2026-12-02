module
public import NPBlockExist
public import FieldCodeBridge
public import ExtensionLarge
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {F K:Type*}[Field F][Field K][Finite F][Finite K]

theorem code_from_full_rank {L:Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
    (hd:5≤finrank F L)(A':Fin 9→Matrix (Fin 6) (Fin 2) L)
    (Y:Submodule F (Fin 9→F)→Matrix (Fin 9) (Fin 9) F)
    (hY:∀U,LinearMap.range (Y U).mulVecLin=U)
    (hRank:∀U,(blockMatrix A' ((Y U).map (algebraMap F L)) (fun _=>1)).rank=2*npQRank U):
    ∃m:ℕ,9≤m∧∃C:Submodule F (Matrix (Fin 9) (Fin m) F),
      ∀ U:Submodule F (Fin 9→F),matrixCodeRank C U=m*npQRank U:=by
  let m:=finrank F (Fin 2→L)
  have hm:m=2*finrank F L:=by rw [show m=finrank F (Fin 2→L) from rfl,Module.finrank_pi_fintype];simp
  let h:(Fin 2→L)≃ₗ[F](Fin m→F):=(Module.finBasis F (Fin 2→L)).equivFun
  refine ⟨m,by omega,matrixCode h A',?_⟩
  intro U
  rw [matrixCode_rank_eq h A' (Y U) U (hY U),hRank,hm]
  ring

theorem np_code_from_blocks (f:F→+*K)(A:Fin 9→Matrix (Fin 6) (Fin 2) K)
    (hA:∀S:Finset (Fin 9),(blockCols A S).rank=2*npRank S):
    ∃m:ℕ,9≤m∧∃C:Submodule F (Matrix (Fin 9) (Fin m) F),
      ∀ U:Submodule F (Fin 9→F),matrixCodeRank C U=m*npQRank U:=by
  classical
  choose Y hY using (fun U:Submodule F (Fin 9→F)=>padded9 U)
  obtain ⟨T,hT,t,ht⟩:=np_specialized_rank f A hA Y hY
  let :FiniteDimensional K T:=hT
  let :Finite T:=Module.finite_of_finite K
  obtain ⟨L,hL,hL5⟩:=large_finite_extension T 5
  let :FiniteDimensional T L:=hL
  let :Finite L:=Module.finite_of_finite T
  let fT:F→+*T:=(algebraMap K T).comp f
  let fL:F→+*L:=(algebraMap T L).comp fT
  let :Algebra F T:=fT.toAlgebra
  let :Algebra F L:=fL.toAlgebra
  let :Module F T:=Algebra.toModule
  let :Module F L:=Algebra.toModule
  let :IsScalarTower F T L:=IsScalarTower.of_algebraMap_eq' rfl
  let :FiniteDimensional F T:=Module.Finite.of_finite
  let :FiniteDimensional F L:=Module.Finite.of_finite
  have hd:finrank F L≥5:=by
    have hmul:=Module.finrank_mul_finrank F T L
    have hp:0<finrank F T:=Module.finrank_pos
    nlinarith
  let A':Fin 9→Matrix (Fin 6) (Fin 2) L:=fun e i b=>algebraMap T L ((algebraMap K T (A e i b))*t e)
  apply code_from_full_rank hd A' Y hY
  intro U
  have he:(blockMatrix A' ((Y U).map (algebraMap F L)) (fun _=>1))=
      (blockMatrix (fun e=>(A e).map (algebraMap K T)) ((Y U).map fT) t).map (algebraMap T L):=by
    funext i jb
    change ∑e:Fin 9,algebraMap T L ((algebraMap K T (A e i jb.2))*t e)*1*fL (Y U e jb.1)=
      algebraMap T L (∑e:Fin 9,algebraMap K T (A e i jb.2)*t e*fT (Y U e jb.1))
    simp only [fL,RingHom.comp_apply,map_sum,map_mul,mul_one]
  rw [he,generic_rank_map,ht]

#print axioms np_code_from_blocks
end
end PureMulti
