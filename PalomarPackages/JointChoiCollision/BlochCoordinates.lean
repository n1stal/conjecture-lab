module
public import RowBorn
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder ComplexConjugate InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000

abbrev BlochSpace := EuclideanSpace ℝ (Fin 3)

@[fun_prop] theorem bloch_measurable : Measurable bloch := by
  unfold bloch
  apply (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  by_cases h0:j=0
  · simp only [h0,ite_true]
    fun_prop
  · by_cases h1:j=1
    · simp only [h0,h1,ite_false,ite_true]
      fun_prop
    · simp only [h0,h1,ite_false]
      fun_prop

@[fun_prop] theorem fromBloch_measurable : Measurable fromBloch := by
  apply Measurable.of_eval_matrix
  intro a b
  unfold fromBloch
  split
  · split <;> fun_prop
  · split <;> fun_prop

theorem hermitian_entry (X:QOp) (hX:X.IsHermitian) (a b:Qubit) :
    star (X b a)=X a b := by
  have he:=congrArg (fun A:QOp=>A a b) hX.eq
  exact he

theorem hermitian_re (X:QOp) (hX:X.IsHermitian) (a b:Qubit) :
    (X b a).re=(X a b).re := by
  have he:=congrArg Complex.re (hermitian_entry X hX a b)
  simpa [Complex.star_def] using he

theorem hermitian_im (X:QOp) (hX:X.IsHermitian) (a b:Qubit) :
    -(X b a).im=(X a b).im := by
  have he:=congrArg Complex.im (hermitian_entry X hX a b)
  simpa [Complex.star_def] using he

theorem hermitian_diag_im (X:QOp) (hX:X.IsHermitian) (a:Qubit) :
    (X a a).im=0 := by
  have h:=hermitian_im X hX a a
  linarith

theorem trace_one_re (X:QOp) (hX:X.trace=1) :
    (X 0 0).re+(X 1 1).re=1 := by
  have he:=congrArg Complex.re hX
  simpa [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Complex.add_re] using he

theorem fromBloch_bloch (X:QOp) (hX:X.IsHermitian) (ht:X.trace=1) :
    fromBloch (bloch X)=X := by
  have h00:=hermitian_diag_im X hX 0
  have h11:=hermitian_diag_im X hX 1
  have hRe:=hermitian_re X hX 0 1
  have hIm:=hermitian_im X hX 0 1
  have hr:=trace_one_re X ht
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [fromBloch,bloch,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>
    linarith

def scoreObs (t:BlochSpace) : QOp := fun a b =>
  if a=b then if a=0 then (t 2:ℂ) else -(t 2:ℂ)
  else if a=0 then (t 0:ℂ)-Complex.I*(t 1:ℂ)
  else (t 0:ℂ)+Complex.I*(t 1:ℂ)

theorem scoreObs_hermitian (t:BlochSpace) : (scoreObs t).IsHermitian := by
  change (scoreObs t)ᴴ=scoreObs t
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [scoreObs,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_re,
      Complex.mul_im,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,sub_eq_add_neg]

theorem bloch_inner_trace (X:QOp) (hX:X.IsHermitian) (ht:X.trace=1) (t:BlochSpace) :
    ⟪bloch X,t⟫_ℝ=(X*scoreObs t).trace.re := by
  have hRe:=hermitian_re X hX 0 1
  have hIm:=hermitian_im X hX 0 1
  have hr:=trace_one_re X ht
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,
    Fin.sum_univ_succ,bloch,scoreObs,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
    Complex.sub_im]
  rw [hRe,←hIm]
  have hh:(X 1 1).re=1-(X 0 0).re:=by linarith
  rw [hh]
  ring

theorem diag_trace_affine (X:QOp) (ht:X.trace=1) (d:Qubit→ℝ) :
    (X*Matrix.diagonal (fun i=>(d i:ℂ))).trace.re =
      d 0*diagonalObs X+d 1*(1-diagonalObs X) := by
  have hr:=trace_one_re X ht
  rw [Matrix.trace,Fin.sum_univ_two]
  simp [Matrix.diag_apply,Matrix.mul_diagonal,Matrix.diagonal_apply_eq,
    Complex.add_re,Complex.mul_re,diagonalObs]
  rw [show (X 1 1).re=1-(X 0 0).re by linarith]
  ring

theorem score_diagonalize (t:BlochSpace) :
    ∃ U:QOp, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ ∃ d:Qubit→ℝ,
      scoreObs t=U*Matrix.diagonal (fun i=>(d i:ℂ))*Uᴴ := by
  let h:=(scoreObs_hermitian t)
  let V:=h.eigenvectorUnitary
  let U:QOp:=V
  let d:=h.eigenvalues
  refine ⟨U,?_,?_,d,?_⟩
  · exact Unitary.coe_star_mul_self V
  · exact Unitary.coe_mul_star_self V
  · have he:=h.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply,U,V,d,Matrix.star_eq_conjTranspose,Function.comp_def] using he

theorem score_trace_rotate (X U:QOp) (d:Qubit→ℝ) (t:BlochSpace)
    (h:scoreObs t=U*Matrix.diagonal (fun i=>(d i:ℂ))*Uᴴ) :
    (X*scoreObs t).trace = ((rotateState Uᴴ X)*Matrix.diagonal (fun i=>(d i:ℂ))).trace := by
  rw [h,rotateState,Matrix.conjTranspose_conjTranspose,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

#print axioms fromBloch_bloch
#print axioms bloch_inner_trace
#print axioms score_diagonalize
end
end C19
