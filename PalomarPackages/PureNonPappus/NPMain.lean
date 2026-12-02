module
public import NPCodeExist
public import NPNoScalarRep
public import NPQRankValid
public import NPGenericSpecialize
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u} [hF:Field F] [hFinite:Finite F]

theorem np_all_field_code :
    ∃m:ℕ,9≤m∧∃C:Submodule F (Matrix (Fin 9) (Fin m) F),
    ∀U:Submodule F (Fin 9→F),matrixCodeRank C U=m*npQRank U:=by
  obtain ⟨T,hT,x,hx⟩:=generic_np_extension (K:=F)
  let :FiniteDimensional F T:=hT
  let :Finite T:=Module.finite_of_finite F
  apply np_code_from_blocks (algebraMap F T) (npGeneric x)
  intro S
  exact hx S

def matrixMultilinear (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  ∃C:Submodule F (Matrix (Fin 9) (Fin m) F),∀U,matrixCodeRank C U=m*r U

def anyScalarRepresentation (r:Submodule F (Fin 9→F)→ℕ):Prop:=
  ∃(K:Type u)(hK:Field K),letI:Field K:=hK
  ∃(f:F→+*K)(d:ℕ)(a:Fin 9→Fin d→K),
  ∀U, FulcherCoordinate.representedRank f a U=r U

/-- Stronger than pure m-multilinearity: no scalar representation in any degree. -/
theorem alfarano_degen_nonpappus_strong :
    QMatroidConnectivity.QRank (npQRank (F:=F)) ∧
    ∃m:ℕ,9≤m∧matrixMultilinear (npQRank (F:=F)) m∧¬anyScalarRepresentation (npQRank (F:=F)):=by
  refine ⟨npQRank_valid,?_⟩
  obtain ⟨m,hm,C,hC⟩:=np_all_field_code (F:=F)
  refine ⟨m,hm,⟨C,hC⟩,?_⟩
  rintro ⟨K,hK,f,d,a,h⟩
  letI:Field K:=hK
  exact np_no_scalar_rep f d a h

#print axioms alfarano_degen_nonpappus_strong
end
end PureMulti
