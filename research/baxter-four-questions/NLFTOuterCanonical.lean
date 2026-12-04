module
public import NLFTWienerHalf
public import NLFTLp2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
open NormedSpace Filter UniformSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

local instance wienerNormedRat : NormedAlgebra ℚ Wiener := NormedAlgebra.restrictScalars ℚ ℂ Wiener

lemma wExp_support (x:Wiener)(hx:WSupport x (fun j=>j≤0)):
    WSupport (NormedSpace.exp x) (fun j=>j≤0) := by
  have hs:=NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) x
  rw [←hs.tsum_eq]
  exact wSupport_tsum _ hs.summable (fun n=>wSupport_smul
    (wSupport_pow hx (by omega) (fun i j hi hj=>by omega) n) _)

lemma wExp_const (x:Wiener)(hx:WSupport x (fun j=>j≤0)):
    wcoef (NormedSpace.exp x) 0=Complex.exp (wcoef x 0) := by
  have hs:=NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) x
  rw [←hs.tsum_eq,wcoef_tsum _ hs.summable]
  simp_rw [wcoef_smul,wcoef_pow_nonpos hx]
  have hC:=NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (wcoef x 0)
  rw [Complex.exp_eq_exp_ℂ]
  simpa [smul_eq_mul] using hC.tsum_eq

lemma wreflect_exp (x:Wiener):
    wreflect (NormedSpace.exp x)=NormedSpace.exp (wreflect x) :=
  NormedSpace.map_exp wreflectHom wreflect_cont x

lemma weval_exp (x:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (NormedSpace.exp x) z hz=Complex.exp (weval x z hz) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (wevalHom z hz) (weval_cont z hz) x

lemma wExp_inverse (x:Wiener):NormedSpace.exp x*NormedSpace.exp (-x)=1 := by
  rw [←NormedSpace.exp_add_of_commute (Commute.all x (-x)),add_neg_cancel,NormedSpace.exp_zero]

def logSymbol (b:Wiener):Wiener := b*wreflect b
def compactLogTerm (b:Wiener)(n:ℕ):Wiener :=
  (-(1/((n+1:ℕ):ℂ))) • (logSymbol b)^(n+1)
def compactLog (b:Wiener):Wiener := ∑' n:ℕ,compactLogTerm b n

lemma compactLog_summable (b:Wiener)(hb:‖b‖<1):Summable (compactLogTerm b) := by
  have hB:0≤‖b‖:=norm_nonneg _
  have hB2:‖b‖^2<1:=by nlinarith
  have hS:‖logSymbol b‖≤‖b‖^2 := by
    unfold logSymbol
    simpa [wnorm_reflect,pow_two] using norm_mul_le b (wreflect b)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (sq_nonneg ‖b‖) hB2) ?_
  intro n
  unfold compactLogTerm
  rw [norm_smul,norm_neg,norm_div,norm_one,Complex.norm_natCast]
  have hn:1≤((n+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos n
  have hq:1/((n+1:ℕ):ℝ)≤1:=(div_le_one (by positivity)).mpr hn
  calc
    _ ≤ ‖(logSymbol b)^(n+1)‖:=mul_le_of_le_one_left (norm_nonneg _) hq
    _ ≤ (‖b‖^2)^(n+1):=(norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hS _)
    _ ≤ (‖b‖^2)^n:=by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg ‖b‖) _) hB2.le

lemma logSymbol_reflect (b:Wiener):wreflect (logSymbol b)=logSymbol b := by
  unfold logSymbol
  rw [wreflect_mul,wreflect_involutive,mul_comm]

lemma compactLog_reflect (b:Wiener)(hb:‖b‖<1):wreflect (compactLog b)=compactLog b := by
  unfold compactLog
  rw [((compactLog_summable b hb).hasSum.map wreflect wreflect_cont).tsum_eq.symm]
  apply tsum_congr
  intro n
  change wreflect (compactLogTerm b n)=compactLogTerm b n
  unfold compactLogTerm
  rw [wreflect_smul]
  have hr:star (-(1/((n+1:ℕ):ℂ)))= -(1/((n+1:ℕ):ℂ)):=by simp
  rw [hr]
  have hpow:wreflect ((logSymbol b)^(n+1))=(wreflect (logSymbol b))^(n+1):=
    map_pow wreflectHom _ _
  rw [hpow,logSymbol_reflect]

/-- The genuine logarithmic symbol on the physical circle. -/
theorem compactLog_eval (b:Wiener)(hb:‖b‖<1)(z:ℂ)(hz:‖z‖=1):
    weval (compactLog b) z hz=(Real.log (1-‖weval b z hz‖^2):ℂ) := by
  let t:ℝ:=‖weval b z hz‖^2
  have ht0:0≤t:=sq_nonneg _
  have ht1:t<1:=by
    have h:=weval_norm_le b z hz
    dsimp [t]
    nlinarith [norm_nonneg (weval b z hz),norm_nonneg b]
  have hS:weval (logSymbol b) z hz=(t:ℂ):=by
    unfold logSymbol
    rw [weval_mul,weval_reflect,complex_mul_star_normsq]
  unfold compactLog
  rw [weval_tsum _ (compactLog_summable b hb)]
  have hr:=Real.hasSum_pow_div_log_of_abs_lt_one (x:=t) (by rwa [abs_of_nonneg ht0])
  have hneg:HasSum (fun n:ℕ=> -(t^(n+1)/((n+1:ℕ):ℝ))) (Real.log (1-t)):=by
    simpa only [neg_neg,Nat.cast_add,Nat.cast_one] using hr.neg
  have hc:=Complex.ofRealCLM.hasSum hneg
  calc
    _ = ∑' n:ℕ,((-(t^(n+1)/((n+1:ℕ):ℝ)):ℝ):ℂ) := by
      apply tsum_congr
      intro n
      unfold compactLogTerm
      rw [weval_smul,show weval ((logSymbol b)^(n+1)) z hz=(weval (logSymbol b) z hz)^(n+1) from map_pow (wevalHom z hz) _ _,hS]
      push_cast
      ring
    _ = _:=hc.tsum_eq

/-- Literal canonical normalized exterior Hardy outer for compact
B<1. The logarithmic boundary modulus is obtained from the genuine
determinant, and half the zero Fourier mode is taken. -/
def canonicalOuter (b:Wiener):Wiener:=NormedSpace.exp (wHalfNeg (compactLog b))
def canonicalInverse (b:Wiener):Wiener:=NormedSpace.exp (-wHalfNeg (compactLog b))

lemma canonical_support (b:Wiener):WSupport (canonicalOuter b) (fun j=>j≤0) :=
  wExp_support _ (wHalfNeg_support _)
lemma canonicalInverse_support (b:Wiener):WSupport (canonicalInverse b) (fun j=>j≤0) :=
  wExp_support _ (wSupport_neg (wHalfNeg_support _))

lemma canonical_inverse (b:Wiener):canonicalOuter b*canonicalInverse b=1 :=
  wExp_inverse _

/-- Exact physical determinant, proved from the true analytic log
series rather than any assumed nonlinear R-H inverse identity. -/
theorem canonical_det (b:Wiener)(hb:‖b‖<1):
    canonicalOuter b*wreflect (canonicalOuter b)=1-b*wreflect b := by
  unfold canonicalOuter
  rw [wreflect_exp,←NormedSpace.exp_add_of_commute (Commute.all _ _),
    wHalfNeg_complete _ (compactLog_reflect b hb)]
  apply weval_ext
  intro z hz
  rw [weval_exp,compactLog_eval b hb z hz,weval_sub,weval_one,weval_mul,weval_reflect,complex_mul_star_normsq]
  have ht:0<1-‖weval b z hz‖^2:=by
    have h:=weval_norm_le b z hz
    nlinarith [norm_nonneg (weval b z hz),norm_nonneg b]
  rw [←Complex.ofReal_exp,Real.exp_log ht]
  push_cast
  ring

def outerA0 (b:Wiener):ℝ:=Real.exp (wcoef (wHalfNeg (compactLog b)) 0).re

lemma outerA0_pos (b:Wiener):0<outerA0 b:=Real.exp_pos _

lemma canonical_const (b:Wiener)(hb:‖b‖<1):
    wcoef (canonicalOuter b) 0=(outerA0 b:ℂ) := by
  unfold canonicalOuter outerA0
  rw [wExp_const _ (wHalfNeg_support _),halfNeg_zero_real _ (compactLog_reflect b hb),←Complex.ofReal_exp,Complex.ofReal_re]

lemma canonicalInverse_const (b:Wiener)(hb:‖b‖<1):
    wcoef (canonicalInverse b) 0=(1/(outerA0 b:ℝ):ℂ) := by
  have hh:=congrArg (fun x:Wiener=>wcoef x 0) (canonical_inverse b)
  rw [wcoef_mul_zero_nonpos (canonical_support b) (canonicalInverse_support b),
    canonical_const b hb,wcoef_one,ite_eq_left rfl] at hh
  have hN:(outerA0 b:ℂ)≠0:=by exact_mod_cast (outerA0_pos b).ne'
  apply mul_left_cancel₀ hN
  calc
    _ = 1:=hh
    _ = _:=by field_simp [hN]

/-- Exact positive lower bound needed in the full inverse estimate. -/
theorem canonical_a0_lower (b:Wiener)(hb:‖b‖<1):
    Real.sqrt (1-‖b‖^2)≤outerA0 b := by
  let r:=Real.sqrt (1-‖b‖^2)
  have hr:0<r:=by unfold r;apply Real.sqrt_pos.mpr;nlinarith [norm_nonneg b]
  have hrs:r^2=1-‖b‖^2:=Real.sq_sqrt (by nlinarith [norm_nonneg b])
  have hV:∀ z:ℂ,∀ hz:‖z‖=1,‖weval (canonicalInverse b) z hz‖≤1/r := by
    intro z hz
    have he:=congrArg (fun x:Wiener=>weval x z hz) (canonical_det b hb)
    rw [weval_mul,weval_reflect,complex_mul_star_normsq,weval_sub,weval_one,weval_mul,weval_reflect,complex_mul_star_normsq] at he
    have hreal:‖weval (canonicalOuter b) z hz‖^2=1-‖weval b z hz‖^2:=by exact_mod_cast he
    have hA:r≤‖weval (canonicalOuter b) z hz‖ := by
      apply (sq_le_sq₀ hr.le (norm_nonneg _)).mp
      rw [hrs,hreal]
      have hh:=pow_le_pow_left₀ (norm_nonneg (weval b z hz)) (weval_norm_le b z hz) 2
      linarith
    have hi:=congrArg (fun x:Wiener=>‖weval x z hz‖) (canonical_inverse b)
    rw [weval_mul,norm_mul,weval_one,norm_one] at hi
    apply (le_div_iff₀ hr).mpr
    have ht:=mul_le_mul_of_nonneg_right hA (norm_nonneg (weval (canonicalInverse b) z hz))
    rw [hi] at ht
    linarith [show ‖weval (canonicalInverse b) z hz‖*r=r*‖weval (canonicalInverse b) z hz‖ by ring]
  have h:=wcoef_le_circle (canonicalInverse b) (1/r) hV 0
  rw [canonicalInverse_const b hb,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (outerA0_pos b)] at h
  exact le_of_one_div_le_one_div (outerA0_pos b) h

#print axioms canonical_det
#print axioms canonical_const
#print axioms canonicalInverse_const
#print axioms canonical_a0_lower
end BaxterNLFT
end
