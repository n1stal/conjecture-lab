module
public import NPMain
public import NPVectorCode
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u} [hF:Field F] [hFinite:Finite F]

/-- Literal Definition 2.13(2): a vector rank-metric code over an extension
of degree m over the base field. -/
def vectorRepresentableAt (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  ∃ (K:Type u)(hK:Field K), letI _hField:Field K:=hK
  ∃ (f:F→+*K), letI _hAlgebra:Algebra F K:=f.toAlgebra
  ∃ (hDim:FiniteDimensional F K), letI _hFD:FiniteDimensional F K:=hDim
  finrank F K=m ∧ ∃ C:Submodule K (Fin 9→K),∀U,vectorCodeRank f C U=r U

/-- Literal pure multilinearity as defined following Definition 2.16. -/
def purelyMultilinear (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  1<m ∧ matrixMultilinear r m ∧ ¬vectorRepresentableAt r m

/-- Section 7(b), affirmative over every finite field. -/
theorem alfarano_degen_open_question_b :
    QMatroidConnectivity.QRank (npQRank (F:=F)) ∧
    ∃m:ℕ,9≤m ∧ purelyMultilinear (npQRank (F:=F)) m :=by
  refine ⟨npQRank_valid,?_⟩
  obtain ⟨m,hm,C,hC⟩:=np_all_field_code (F:=F)
  refine ⟨m,hm,by omega,⟨C,hC⟩,?_⟩
  rintro ⟨K,hK,f,hDim,hdeg,D,hD⟩
  letI _hField:Field K:=hK
  exact np_no_vector_code f D hD

/-- Section 7(a), affirmative; in fact a purely multilinear q-matroid
exists over every finite base field already on nine coordinates. -/
theorem alfarano_degen_open_question_a :
    ∃ r:Submodule F (Fin 9→F)→ℕ,QMatroidConnectivity.QRank r ∧
      ∃ m:ℕ,purelyMultilinear r m:=by
  obtain ⟨hr,m,_,hm⟩:=alfarano_degen_open_question_b (F:=F)
  exact ⟨npQRank,hr,m,hm⟩

#print axioms alfarano_degen_open_question_a
#print axioms alfarano_degen_open_question_b
end
end PureMulti
