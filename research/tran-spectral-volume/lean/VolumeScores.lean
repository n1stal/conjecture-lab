module
public import VolumeStability
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2000000
variable {J:Type*}[Fintype J][DecidableEq J]

theorem trace_eigenvalues (W:Matrix J J ℂ)(hh:W.IsHermitian):W.trace.re=∑i,hh.eigenvalues i:=by
  simp [hh.trace_eq_sum_eigenvalues]

/-- Trace pairing with any contraction is a weighted sum of actual real eigenvalues. -/
theorem trace_pair_eigenweights (W P:Matrix J J ℂ)(hh:W.IsHermitian)
    (hp:P.PosSemidef)(hP:P≤1):
    ∃y:J→ℝ,(∀i,0≤y i∧y i≤1)∧(∑i,y i=P.trace.re)∧
      (W*P).trace.re=∑i,hh.eigenvalues i*y i:=by
  let U:Matrix J J ℂ:=hh.eigenvectorUnitary
  let l:=hh.eigenvalues
  let Y:=Uᴴ*P*U
  have u1:Uᴴ*U=1:=hh.eigenvectorUnitary.property.1
  have u2:U*Uᴴ=1:=hh.eigenvectorUnitary.property.2
  have spec:W=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have yp:Y.PosSemidef:=hp.conjTranspose_mul_mul_same U
  have y1: (1-Y).PosSemidef:=by
    have h: (1-P).PosSemidef:=(sub_nonneg.mpr hP).posSemidef
    simpa [Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,u1] using h.conjTranspose_mul_mul_same U
  refine ⟨fun i=>(Y i i).re,?_,?_,?_⟩
  · intro i
    exact ⟨(Complex.nonneg_iff.mp (yp.diag_nonneg (i:=i))).1,by
      have h:0≤((1-Y) i i).re:=(Complex.nonneg_iff.mp (y1.diag_nonneg (i:=i))).1
      simpa [Matrix.one_apply,Complex.sub_re,sub_nonneg] using h⟩
  · rw [←Complex.re_sum]
    change Y.trace.re=P.trace.re
    dsimp [Y]; rw [Matrix.trace_mul_cycle,u2,Matrix.one_mul]
  · conv_lhs => rw [spec]
    change (U*diagonal (fun i=>(l i:ℂ))*Uᴴ*P).trace.re=_
    have e:(U*diagonal (fun i=>(l i:ℂ))*Uᴴ*P).trace=(diagonal (fun i=>(l i:ℂ))*Y).trace:=by
      simp only [Matrix.mul_assoc,Y]
      rw [Matrix.trace_mul_comm U]
      simp only [Matrix.mul_assoc]
    rw [e,Matrix.trace,Complex.re_sum]
    apply sum_congr rfl;intro i _
    simp [Matrix.diag,Matrix.diagonal_mul,Complex.mul_re,l]

theorem trace_pair_upper (W P:Matrix J J ℂ)(hh:W.IsHermitian)
    (hp:P.PosSemidef)(hP:P≤1):
    (W*P).trace.re≤‖W‖*P.trace.re ∧ -(W*P).trace.re≤‖W‖*P.trace.re:=by
  obtain ⟨y,hy,hys,ht⟩:=trace_pair_eigenweights W P hh hp hP
  rw [ht,←hys,Finset.mul_sum,←Finset.sum_neg_distrib]
  constructor
  · apply sum_le_sum;intro i _
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (eigen_abs_le_norm W hh i)) (hy i).1
  · apply sum_le_sum;intro i _
    rw [←neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (eigen_abs_le_norm W hh i)) (hy i).1

theorem trace_pair_negative_mass (W P:Matrix J J ℂ)(hh:W.IsHermitian)
    (hp:P.PosSemidef)(hP:P≤1):
    -(W*P).trace.re≤(traceNormHerm W hh-W.trace.re)/2:=by
  obtain ⟨y,hy,hys,ht⟩:=trace_pair_eigenweights W P hh hp hP
  rw [ht,traceNormHerm,trace_eigenvalues W hh,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
  apply sum_le_sum;intro i _
  generalize hh.eigenvalues i=l
  by_cases h:0≤l
  · rw [abs_of_nonneg h,sub_self,zero_div]
    exact neg_nonpos.mpr (mul_nonneg h (hy i).1)
  · rw [abs_of_nonpos (le_of_not_ge h)]
    have e:=mul_le_mul_of_nonneg_left (hy i).2 (show 0≤-l by linarith)
    nlinarith only [e]

theorem trace_pair_complement (W P:Matrix J J ℂ)(hh:W.IsHermitian)
    (hp:P.PosSemidef)(hP:P≤1):
    -(W*P).trace.re≤‖W‖*((Fintype.card J:ℝ)-P.trace.re)-W.trace.re:=by
  have Qp:(1-P).PosSemidef:=(sub_nonneg.mpr hP).posSemidef
  have Q1:(1-P)≤1:=sub_le_self _ hp.nonneg
  have e:=(trace_pair_upper W (1-P) hh Qp Q1).1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,Matrix.trace_sub,Complex.sub_re] at e
  simp only [Matrix.trace_one,Complex.natCast_re] at e
  linarith

#print axioms trace_pair_upper
#print axioms trace_pair_negative_mass
#print axioms trace_pair_complement
end
end AbsoluteVolume
