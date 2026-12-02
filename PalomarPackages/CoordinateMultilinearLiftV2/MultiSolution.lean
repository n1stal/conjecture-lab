module
public import CodeConverse
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

def ClassicalMultiRep (F:Type*) [hFF:Field F] (M:Matroid E):Prop :=
  ∃ m r:ℕ,0<m ∧ ∃ A:E→Matrix (Fin r) (Fin m) F,BlockRepresents M A

def QMultiRep (rQ:Submodule F (E→F)→ℕ):Prop:=
  ∃ m:ℕ,0<m ∧ ∃ C:Submodule F (Matrix E (Fin m) F),
    ∀ U:Submodule F (E→F),matrixCodeRank C U=m*rQ U

/-- A coordinate q-matroid is matrix-code representable exactly when
the ordinary matroid is multilinearly representable over the same ground field. -/
theorem coordinate_multilinear_iff [hFinite:Fintype F]
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M):
    QMultiRep rQ ↔ ClassicalMultiRep F M :=by
  constructor
  · rintro ⟨m,hm,C,hC⟩
    exact ⟨m,finrank F C,hm,codeColumns C,block_rep_from_code rQ hr M hc C hC⟩
  · rintro ⟨m,r,hm,A,hA⟩
    exact matrix_code_from_blocks rQ hr M hc (RingHom.id F) A hA hm

#print axioms coordinate_multilinear_iff
end
end CoordinateMulti
