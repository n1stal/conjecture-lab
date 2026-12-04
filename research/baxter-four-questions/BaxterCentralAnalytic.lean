module
public import BaxterCentralPoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def centralEvalA (p:ℕ)(θ:ℝ)(n:ℕ)(w:ℂ):ℂ:=antiEval (centralA p θ n) w
def centralEvalC (p:ℕ)(θ:ℝ)(n:ℕ)(w:ℂ):ℂ:=antiEval (centralC p θ n) w

@[simp] lemma centralEvalA_zero (p:ℕ)(θ:ℝ)(w:ℂ):centralEvalA p θ 0 w=1:=by simp [centralEvalA]
@[simp] lemma centralEvalC_zero (p:ℕ)(θ:ℝ)(w:ℂ):centralEvalC p θ 0 w=0:=by simp [centralEvalC]

lemma central_eval_succ (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ)(w:ℂ):
    centralEvalA p θ (n+1) w=(Real.cos θ:ℂ)*centralEvalA p θ n w-
      (Real.sin θ:ℂ)*(w^p*centralEvalC p θ n w) ∧
    centralEvalC p θ (n+1) w=(Real.sin θ:ℂ)*centralEvalA p θ n w+
      (Real.cos θ:ℂ)*(w^p*centralEvalC p θ n w) := by
  have hC:=gridNeg_nonpos (central_gridNeg p θ hθ hθ' n).2
  unfold centralEvalA centralEvalC
  rw [centralA_succ p θ hθ hθ',centralC_succ p θ hθ hθ']
  simp only [antiEval_add,antiEval_sub,antiEval_scalar_mul,antiEval_shift _ p w hC, and_self]

lemma rotation_energy (a b:ℂ)(c s:ℝ):
    ‖(c:ℂ)*a-(s:ℂ)*b‖^2+‖(s:ℂ)*a+(c:ℂ)*b‖^2=
      (c^2+s^2)*(‖a‖^2+‖b‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Actual analytic two-component recursion contracts even strictly
inside the reciprocal disk. This also proves the boundary energy
without assuming a maximum principle. -/
theorem central_energy (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ)(w:ℂ)(hw:‖w‖≤1):
    ‖centralEvalA p θ n w‖^2+‖centralEvalC p θ n w‖^2≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ha,hc⟩:=central_eval_succ p θ hθ hθ' n w
    rw [ha,hc,rotation_energy,show Real.cos θ^2+Real.sin θ^2=1 by linarith [Real.sin_sq_add_cos_sq θ],one_mul]
    have hh:‖w^p*centralEvalC p θ n w‖≤‖centralEvalC p θ n w‖ := by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
    have hs:=pow_le_pow_left₀ (norm_nonneg (w^p*centralEvalC p θ n w)) hh 2
    linarith

/-- Positive-real diagonal bound in the full actual analytic disk. -/
theorem central_re_lower (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(w:ℂ)(hw:‖w‖≤1):
    ∀ n:ℕ,(n:ℝ)*θ≤Real.pi/2→Real.cos ((n:ℝ)*θ)≤(centralEvalA p θ n w).re := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hN
    have hn:(n:ℝ)*θ≤Real.pi/2:=by push_cast at hN;linarith
    have hA:=ih hn
    have hn0:0≤(n:ℝ)*θ:=by positivity
    have hcos:0≤Real.cos ((n:ℝ)*θ):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hn⟩
    have hsin:0≤Real.sin ((n:ℝ)*θ):=Real.sin_nonneg_of_nonneg_of_le_pi hn0 (by linarith [Real.pi_pos])
    let A:=centralEvalA p θ n w
    let C:=centralEvalC p θ n w
    have hr:Real.cos ((n:ℝ)*θ)≤‖A‖:=hA.trans ((le_abs_self A.re).trans (Complex.abs_re_le_norm A))
    have hr2:=pow_le_pow_left₀ hcos hr 2
    have hE:=central_energy p θ hθ hθ' n w hw
    have hC2:‖C‖^2≤Real.sin ((n:ℝ)*θ)^2:=by
      change ‖A‖^2+‖C‖^2≤1 at hE
      linarith [Real.sin_sq_add_cos_sq ((n:ℝ)*θ)]
    have hC:‖C‖≤Real.sin ((n:ℝ)*θ):=(sq_le_sq₀ (norm_nonneg C) hsin).mp hC2
    have hz:(w^p*C).re≤Real.sin ((n:ℝ)*θ) := calc
      _ ≤ ‖w^p*C‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖C‖ := by
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
      _ ≤ _ := hC
    rw [(central_eval_succ p θ hθ hθ' n w).1]
    have hre (x:ℝ)(z:ℂ):((x:ℂ)*z).re=x*z.re:=by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Complex.sub_re,hre,hre]
    change Real.cos (((n+1:ℕ):ℝ)*θ)≤Real.cos θ*A.re-Real.sin θ*(w^p*C).re
    have h1:=mul_le_mul_of_nonneg_left hA (central_cos_pos θ hθ hθ').le
    have h2:=mul_le_mul_of_nonneg_left hz (central_sin_nonneg θ hθ hθ')
    rw [show (((n+1:ℕ):ℝ)*θ)=((n:ℝ)*θ+θ) by push_cast;ring,Real.cos_add]
    linarith [show Real.cos θ*Real.cos ((n:ℝ)*θ)=Real.cos ((n:ℝ)*θ)*Real.cos θ by ring,
      show Real.sin θ*Real.sin ((n:ℝ)*θ)=Real.sin ((n:ℝ)*θ)*Real.sin θ by ring]

theorem central_value_one (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    evalL (centralPair p θ n).a 1 one_ne_zero=(Real.cos ((n:ℝ)*θ):ℂ) ∧
      evalL (centralPair p θ n).b 1 one_ne_zero=(Real.sin ((n:ℝ)*θ):ℂ) := by
  have hAC:centralEvalA p θ n 1=(Real.cos ((n:ℝ)*θ):ℂ) ∧
      centralEvalC p θ n 1=(Real.sin ((n:ℝ)*θ):ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ha,hc⟩:=central_eval_succ p θ hθ hθ' n 1
      rw [ha,hc,one_pow,one_mul,ih.1,ih.2]
      rw [show (((n+1:ℕ):ℝ)*θ)=(n:ℝ)*θ+θ by push_cast;ring,Real.cos_add,Real.sin_add]
      push_cast
      constructor <;> ring
  unfold centralEvalA centralEvalC centralA centralC at hAC
  rw [antiEval_one_eval,antiEval_one_eval,eval_shift,one_zpow,one_mul] at hAC
  exact hAC

theorem central_norm_bound (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    pairNorm (centralPair p θ n)≤Real.exp ((n:ℝ)*θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centralPair_succ,transfer_tan _ θ hθ hθ']
    have ht:pairNorm (⟨scalar (Real.cos θ:ℂ),mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ)⟩:LoopPair)
        =Real.cos θ+Real.sin θ:=by
      change Wnorm (scalar (Real.cos θ:ℂ))+Wnorm (mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ))=_
      rw [Wnorm_scalar,Wnorm_mono,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (central_cos_pos θ hθ hθ'),abs_of_nonneg (central_sin_nonneg θ hθ hθ')]
    have he:Real.cos θ+Real.sin θ≤Real.exp θ:=by
      linarith [Real.cos_le_one θ,Real.sin_le hθ,Real.add_one_le_exp θ]
    refine (pairNorm_mul_le _ _ _).trans ?_
    rw [ht,show (((n+1:ℕ):ℝ)*θ)=(n:ℝ)*θ+θ by push_cast;ring,Real.exp_add]
    exact mul_le_mul ih he (add_nonneg (central_cos_pos θ hθ hθ').le (central_sin_nonneg θ hθ hθ')) (Real.exp_nonneg _)

lemma tan_small_bound (θ:ℝ)(hθ:0≤θ)(hθ':θ≤Real.pi/4):Real.tan θ≤2*θ := by
  have hc:1/2≤Real.cos θ := calc
    _ ≤ Real.cos (Real.pi/4) := by
      rw [Real.cos_pi_div_four]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    _ ≤ _ := Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos]) hθ'
  rw [Real.tan_eq_sin_div_cos]
  apply (div_le_iff₀ (by linarith : 0<Real.cos θ)).mpr
  have h:=mul_le_mul_of_nonneg_left hc (by positivity : 0≤2*θ)
  linarith [Real.sin_le hθ]

#print axioms central_energy
#print axioms central_re_lower
#print axioms central_value_one
#print axioms central_norm_bound
#print axioms tan_small_bound
end BaxterNLFT
end
