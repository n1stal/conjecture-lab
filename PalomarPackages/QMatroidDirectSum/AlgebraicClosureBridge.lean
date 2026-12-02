module
public import DirectCriterion
public import CommonExtension
public import RecskiBaseChange
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F K L:Type u}[hFieldF:Field F][hFieldK:Field K][hFieldL:Field L]
variable {V:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable {f:F→+*K}{n:ℕ}

def mapSemilinear (g:K→+*L)(A:V→ₛₗ[f](Fin n→K)):V→ₛₗ[g.comp f](Fin n→L) where
  toFun x i:=g (A x i)
  map_add' x y:=by ext i; simp
  map_smul' c x:=by
    ext i
    change g (A (c•x) i)=g (f c)*g (A x i)
    rw [map_smulₛₗ]
    exact map_mul g _ _

theorem map_semilinear_rank (g:K→+*L)(A:V→ₛₗ[f](Fin n→K))(U:Submodule F V):
    dim (semilinearImage (mapSemilinear g A) U)=dim (semilinearImage A U) := by
  classical
  let h:=RecskiRank.map_rank_eq g (fun x:V=>A x) (U:Set V)
  exact h

variable {W:Type*}[hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]
variable [hFiniteF:Fintype F]

def FiniteExtensionRep (r:Submodule F V→ℕ)(s:Submodule F W→ℕ):Prop :=
  ∃ (K:Type u) (hK:Field K), letI : Field K:=hK
    Finite K ∧ ∃ f:F→+*K,DirectRep f r s

/-- Existence over some finite extension is exactly existence over one fixed
algebraic closure. The descent uses only finitely many actual entries. -/
theorem finiteExtensionRep_iff_algClosure
    (r:Submodule F V→ℕ)(s:Submodule F W→ℕ):
    FiniteExtensionRep r s ↔ DirectRep (algebraMap F (AlgebraicClosure F)) r s := by
  classical
  constructor
  · rintro ⟨K,hK,hfin,f,n,A,hA⟩
    let : Field K:=hK
    let : Finite K:=hfin
    let : Algebra F K:=f.toAlgebra
    let : Module.Finite F K:=Module.Finite.of_finite
    let g:K→ₐ[F]AlgebraicClosure F:=IsAlgClosed.lift
    have hg:g.toRingHom.comp f=algebraMap F (AlgebraicClosure F):=by
      ext x
      exact g.commutes x
    change DirectRep _ _ _
    rw [←hg]
    exact ⟨n,mapSemilinear g.toRingHom A,fun U=> (map_semilinear_rank g.toRingHom A U).trans (hA U)⟩
  · rintro ⟨n,A,hA⟩
    let S:Set (AlgebraicClosure F):=range (fun p:(V×W)×Fin n=>A p.1 p.2)
    let T:IntermediateField F (AlgebraicClosure F):=IntermediateField.adjoin F S
    let : Finite S:=inferInstance
    have hf:Finite T:=by
      let : FiniteDimensional F T:=inferInstance
      let b:=Module.finBasis F T
      exact Finite.of_injective b.repr b.repr.injective
    let B:(V×W)→ₛₗ[algebraMap F T](Fin n→T):=
      { toFun:=fun v i=>⟨A v i,IntermediateField.subset_adjoin F S ⟨(v,i),rfl⟩⟩
        map_add':=by intro x y; ext i; exact congrFun (map_add A x y) i
        map_smul':=by
          intro c x
          ext i
          exact congrFun (map_smulₛₗ A c x) i }
    let g:T→+*(AlgebraicClosure F):=T.subtype
    refine ⟨T,inferInstance,hf,algebraMap F T,n,B,?_⟩
    intro U
    have hh:=RecskiRank.map_rank_eq g (fun v:V×W=>B v) (U:Set (V×W))
    change dim (semilinearImage A U)=dim (semilinearImage B U) at hh
    exact hh.symm.trans (hA U)


#print axioms finiteExtensionRep_iff_algClosure
end
end QDirectSum
