module
public import QubitLocalFrame
public import QubitFrobeniusBall

@[expose] public section
open Matrix Complex PPTBoundary Finset
open scoped ComplexConjugate ComplexOrder Kronecker BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]
theorem unitary_frob(U:unitary (Matrix K K ℂ))(X:Matrix K K ℂ):
    eFrob ((U:Matrix K K ℂ)*X*(U:Matrix K K ℂ)ᴴ)=eFrob X:=by
  let M:Matrix K K ℂ:=U
  have hu:Mᴴ*M=1:=U.property.1
  have hs: (M*X*Mᴴ)ᴴ*(M*X*Mᴴ)=M*(Xᴴ*X)*Mᴴ:=by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Mᴴ M (X*Mᴴ),hu,Matrix.one_mul]
  rw [eFrob,eFrob,←hsNormSq_sum,←hsNormSq_sum]
  change ((M*X*Mᴴ)ᴴ*(M*X*Mᴴ)).trace.re=(Xᴴ*X).trace.re
  rw [hs,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
theorem frame_frob(U:unitary (Matrix A A ℂ))(V:unitary (Matrix B B ℂ))(X:Matrix (A×B) (A×B) ℂ):
    eFrob (frame U V X)=eFrob X:=unitary_frob ⟨_,kronecker_mem_unitary U.property V.property⟩ X


#print axioms frame_frob
end
end QubitCollar
