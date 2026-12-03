module
public import RelativePairFrame

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K I J:Type*}[Fintype K][Fintype I][Fintype J]
  [DecidableEq K][DecidableEq I][DecidableEq J]

def momentConstant(d:ℕ):ℝ:=(4:ℝ)^d*(52:ℝ)^(2*d)
theorem momentConstant_pos(d:ℕ):0<momentConstant d:=by unfold momentConstant;positivity

theorem factor_compress_trace (L:Matrix J K ℂ)(H:Matrix K K ℂ):
    (L*H*Lᴴ).trace=(H*(Lᴴ*L)).trace:=by
  rw [Matrix.trace_mul_cycle,←Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem cross_factor_norm_sq (L:Matrix I K ℂ)(R:Matrix J K ℂ)
    (H:Matrix K K ℂ)(hh:H.IsHermitian):
    ‖L*H*Rᴴ‖^2=(H*(Lᴴ*L)*H*(Rᴴ*R)).trace.re:=by
  rw [frob_sq_trace,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hh.eq]
  have e: R*(H*Lᴴ)*(L*H*Rᴴ)=R*(H*(Lᴴ*L)*H)*Rᴴ:=by
    simp only [Matrix.mul_assoc]
  rw [e,factor_compress_trace]

/-- The finite polynomial moment inequality controls any actual Gram
factor compression; no square root or dimension-dependent estimates. -/
theorem compressed_moment_bound {d:ℕ}{z:(I→NoiseΩ)→K→ℂ}(hz:HoloPoly d z)
    (H:Matrix K K ℂ)(hh:H.IsHermitian)(hp:∀x,0≤(ses H (z x) (z x)).re)
    (L:Matrix J K ℂ)(hL:Lᴴ*L=covariance z):
    ‖L*H*Lᴴ‖≤momentConstant d*(H*covariance z).trace.re:=by
  have h:=covariance_full_moment hz H hh hp
  have ht:0≤(H*covariance z).trace.re:=by rw [←cov_mean_form];exact expect_nonneg' _ hp
  have e:‖L*H*Lᴴ‖^2=(H*covariance z*H*covariance z).trace.re:=by
    rw [cross_factor_norm_sq L L H hh,hL]
  rw [←e] at h
  have q:( (1/4:ℝ)^d*‖L*H*Lᴴ‖)^2≤((52:ℝ)^(2*d)*(H*covariance z).trace.re)^2:=by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show d*2=2*d by omega,show 2*d*2=4*d by omega]
    exact h
  have line: (1/4:ℝ)^d*‖L*H*Lᴴ‖≤(52:ℝ)^(2*d)*(H*covariance z).trace.re:=
    (sq_le_sq₀ (by positivity) (by positivity)).mp q
  have eq: (4:ℝ)^d*(1/4:ℝ)^d=1:=by rw [←mul_pow];norm_num
  have out:=mul_le_mul_of_nonneg_left line (show 0≤(4:ℝ)^d by positivity)
  rw [←mul_assoc,eq,one_mul] at out
  simpa only [momentConstant,mul_assoc] using out

theorem gram_factor_exists (M:Matrix K K ℂ)(h:M.PosSemidef):
    ∃L:Matrix K K ℂ,Lᴴ*L=M:=by
  obtain ⟨L,hL⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨L,hL.symm⟩

theorem gramDefect_symm(H A B:Matrix K K ℂ):
    (H*A*H*B).trace=(H*B*H*A).trace:=by
  rw [Matrix.mul_assoc (H*A),Matrix.trace_mul_comm,←Matrix.mul_assoc]

theorem matrix_sandwich_form(H C:Matrix K K ℂ)(hh:H.IsHermitian)(c:ℝ)(v:K→ℂ):
    (ses (c •H-H*C*H) v v).re=
      c*(ses H v v).re-(ses (H*C*H) v v).re:=by
  simp [ses,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    Complex.sub_re,Complex.smul_re]
end
end SchmidtCollar
#print axioms SchmidtCollar.compressed_moment_bound
