module
public import QubitWhitening
public import LocalContact

@[expose] public section
open Matrix Complex PPTBoundary
open scoped ComplexConjugate ComplexOrder Kronecker BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
theorem frame_compose (A1 A2:Matrix A A ℂ)(B1 B2:Matrix B B ℂ)(X:Matrix (A×B) (A×B) ℂ):
    frame A2 B2 (frame A1 B1 X)=frame (A2*A1) (B2*B1) X:=by
  unfold frame
  rw [mul_kronecker_mul,conjTranspose_mul]
  simp [Matrix.mul_assoc]
theorem frame_identity (X:Matrix (A×B) (A×B) ℂ):frame (1:Matrix A A ℂ) (1:Matrix B B ℂ) X=X:=by simp [frame]
theorem frame_ppt_nonsep (A0:Matrix A A ℂ)(B0:Matrix B B ℂ)(A1:Matrix A A ℂ)(B1:Matrix B B ℂ)
    (ha:A1*A0=1)(hb:B1*B0=1){X:Matrix (A×B) (A×B) ℂ}
    (hx:X.PosSemidef)(hp:(HildebrandPhysical.pt X).PosSemidef)(he:¬Separable X):
    (frame A0 B0 X).PosSemidef ∧ (HildebrandPhysical.pt (frame A0 B0 X)).PosSemidef ∧ ¬Separable (frame A0 B0 X):=by
  refine ⟨hx.mul_mul_conjTranspose_same _,?_ ,?_⟩
  · rw [pt_frame];exact hp.mul_mul_conjTranspose_same _
  · intro h
    have g:=frame_preserves_sep A1 B1 h
    rw [frame_compose,ha,hb,frame_identity] at g
    exact he g


#print axioms frame_ppt_nonsep
end
end QubitCollar
