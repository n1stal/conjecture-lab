module
public import CompressedMoment

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {A B I J K Ω:Type*}[Fintype A][Fintype B][Fintype I][Fintype J][Fintype K]
  [DecidableEq A][DecidableEq B][DecidableEq I][DecidableEq J][DecidableEq K]
  [Fintype Ω][Nonempty Ω]

theorem frameDefect_symm(H A B:Matrix K K ℂ):
    frameDefect H A B=frameDefect H B A:=by
  unfold frameDefect
  rw [gramDefect_symm H A B,mul_comm]

/-- Conditional Gram Cauchy and the uniform fourth-moment estimate control
the difference between the genuine Gram-compressed conditional second
moment and the corresponding cross-block square. -/
theorem conditional_cross_moment(q:A×B→ℂ)(H:Mat A B)(hh:H.IsHermitian)
    (hb:relativeKPositive 2 (holeProj q) H)
    (f:(I→NoiseΩ)→A×B→ℂ)(g:Ω→A×B→ℂ){d:ℕ}(fh:HoloPoly d f)
    (fp:∀x,IsProduct (f x))(gp:∀y,IsProduct (g y))
    (fo:∀x,linf q (f x)=0)(go:∀y,linf q (g y)=0)
    (L:Matrix J (A×B) ℂ)(R:Matrix K (A×B) ℂ)
    (hL:Lᴴ*L=covariance f)(hR:Rᴴ*R=covariance g):
    ‖(H*covariance g).trace.re •(L*H*Lᴴ)-
       (L*H*Rᴴ)*(L*H*Rᴴ)ᴴ‖≤momentConstant d*frameDefect H (covariance f) (covariance g):=by
  let M:=covariance f
  let N:=covariance g
  let b:ℝ:=(H*N).trace.re
  let G:=b •H-H*N*H
  have nh:N.IsHermitian:=(covariance_psd g).isHermitian
  have gh:G.IsHermitian:=by
    unfold G Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,hh.eq,nh.eq]
    simp only [star_trivial,Matrix.mul_assoc]
  have hp(x):0≤(ses G (f x) (f x)).re:=by
    unfold G
    rw [matrix_sandwich_form H N hh b]
    exact sub_nonneg.mpr (by
      simpa only [b,N,mul_comm] using relative_conditional_gram q H hh hb (f x) (fp x) (fo x) g gp go)
  have h:=compressed_moment_bound fh G gh hp L hL
  have eqcross:(L*H*Rᴴ)*(L*H*Rᴴ)ᴴ=L*(H*N*H)*Lᴴ:=by
    calc
      _=L*H*(Rᴴ*R)*H*Lᴴ:=by
        rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hh.eq]
        simp only [Matrix.mul_assoc]
      _=_:=by rw [show Rᴴ*R=N from hR];simp only [Matrix.mul_assoc]
  have eqL:L*G*Lᴴ=b •(L*H*Lᴴ)-(L*H*Rᴴ)*(L*H*Rᴴ)ᴴ:=by
    unfold G
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,eqcross]
  have eqT:(G*M).trace.re=frameDefect H M N:=by
    unfold G frameDefect b
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Complex.sub_re,
      Matrix.trace_smul,Complex.smul_re,gramDefect_symm H N M]
    change (H*N).trace.re*(H*M).trace.re-_ = _
    ring
  rw [eqL,show covariance f=M from rfl,eqT] at h
  exact h

end
end SchmidtCollar
#print axioms SchmidtCollar.conditional_cross_moment

