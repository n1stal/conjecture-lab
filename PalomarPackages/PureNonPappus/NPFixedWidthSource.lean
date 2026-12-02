module
public import NPSource
public import NPEffectiveWidth
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u} [hF:Field F] [hFinite:Finite F]

/-- Effective strengthening of the original question: the same width 168 works
for every finite base field. No claim of optimality of this width. -/
theorem alfarano_degen_uniform_width_168 :
    QMatroidConnectivity.QRank (npQRank (F:=F)) ∧
    purelyMultilinear (npQRank (F:=F)) 168 := by
  refine ⟨npQRank_valid,by decide,?_ ,?_⟩
  · exact np_code_effective_width F
  · rintro ⟨K,hK,f,hDim,hdeg,D,hD⟩
    letI _hField:Field K:=hK
    exact np_no_vector_code f D hD

#print axioms alfarano_degen_uniform_width_168
#print axioms alfarano_degen_open_question_a
#print axioms alfarano_degen_open_question_b
end
end PureMulti
