module
public import FPIActual
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def Good (p r:ℂ) : Prop := p≠0 ∧ ‖r‖≤‖p‖

private theorem good_pad (q r z:ℂ) (n:ℕ) (hz:‖z‖≤1) (h:Good q r) :
    Good q (z^n*r) := by
  refine ⟨h.1,?_⟩
  rw [norm_mul,norm_pow]
  have hp:‖z‖^n≤1:=pow_le_one₀ (norm_nonneg _) hz
  calc
    _ ≤ 1*‖r‖ :=mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ ≤ ‖q‖ :=by simpa using h.2

/-- A finite Schur reversal step, proved directly by norm algebra. -/
private theorem good_lift (a c k:ℝ) (p r q v:ℂ)
    (ha:|c|<a) (hk:0<k) (hq:Good q v)
    (hp:(a:ℂ)*p-(c:ℂ)*r=(k:ℂ)*q)
    (hr:(a:ℂ)*r-(c:ℂ)*p=(k:ℂ)*v) : Good p r := by
  have ha0:0<a:=(abs_nonneg c).trans_lt ha
  have hd:0<a^2-c^2:=by
    have hcc: c^2=|c|^2:=by rw [sq_abs]
    rw [hcc]
    have hm:=mul_pos (sub_pos.mpr ha) (add_pos_of_pos_of_nonneg ha0 (abs_nonneg c))
    nlinarith
  have he1:((a^2-c^2:ℝ):ℂ)*p=(k:ℂ)*((a:ℂ)*q+(c:ℂ)*v):=by
    push_cast
    linear_combination (a:ℂ)*hp+(c:ℂ)*hr
  have he2:((a^2-c^2:ℝ):ℂ)*r=(k:ℂ)*((a:ℂ)*v+(c:ℂ)*q):=by
    push_cast
    linear_combination (a:ℂ)*hr+(c:ℂ)*hp
  have hqpos:0<‖q‖:=norm_pos_iff.mpr hq.1
  have hsum:(a:ℂ)*q+(c:ℂ)*v≠0:=by
    intro h
    have h' : (a:ℂ)*q= -((c:ℂ)*v):=by linear_combination h
    have hnorm:=congrArg norm h'
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha0] at hnorm
    have hh:=mul_le_mul_of_nonneg_left hq.2 (abs_nonneg c)
    have hh':|c| *‖q‖<a*‖q‖:=mul_lt_mul_of_pos_right ha hqpos
    linarith
  refine ⟨?_,?_⟩
  · intro hzero
    rw [hzero,mul_zero] at he1
    exact (mul_ne_zero (by exact_mod_cast (ne_of_gt hk)) hsum) he1.symm
  have hsq :
      ‖(a:ℂ)*q+(c:ℂ)*v‖^2-‖(a:ℂ)*v+(c:ℂ)*q‖^2 =
        (a^2-c^2)*(‖q‖^2-‖v‖^2) := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hh:0≤‖q‖^2-‖v‖^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (add_nonneg (norm_nonneg q) (norm_nonneg v))]
  have hnorm:‖(a:ℂ)*v+(c:ℂ)*q‖≤‖(a:ℂ)*q+(c:ℂ)*v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [mul_nonneg hd.le hh]
  have h1:=congrArg norm he1
  have h2:=congrArg norm he2
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,abs_of_pos hd] at h1 h2
  by_contra! h
  have hlt:=mul_lt_mul_of_pos_left h hd
  have hle:=mul_le_mul_of_nonneg_left hnorm hk.le
  linarith

def P0 (x:ℝ) (z:ℂ) : ℂ := ((1:ℝ):ℂ)*z^0
def R0 (x:ℝ) (z:ℂ) : ℂ := ((1:ℝ):ℂ)*z^0
def P1 (x:ℝ) (z:ℂ) : ℂ := ((1-x:ℝ):ℂ)*z^0+((2*x:ℝ):ℂ)*z^1
def R1 (x:ℝ) (z:ℂ) : ℂ := ((2*x:ℝ):ℂ)*z^0+((1-x:ℝ):ℂ)*z^1
def P2 (x:ℝ) (z:ℂ) : ℂ := ((1:ℝ):ℂ)*z^0+((2*x:ℝ):ℂ)*z^1+((-x:ℝ):ℂ)*z^2
def R2 (x:ℝ) (z:ℂ) : ℂ := ((-x:ℝ):ℂ)*z^0+((2*x:ℝ):ℂ)*z^1+((1:ℝ):ℂ)*z^2
def P4 (x:ℝ) (z:ℂ) : ℂ := ((1:ℝ):ℂ)*z^0+((2*x:ℝ):ℂ)*z^1+((-(x+x^2):ℝ):ℂ)*z^2+((2*x^2:ℝ):ℂ)*z^3+((x:ℝ):ℂ)*z^4
def R4 (x:ℝ) (z:ℂ) : ℂ := ((x:ℝ):ℂ)*z^0+((2*x^2:ℝ):ℂ)*z^1+((-(x+x^2):ℝ):ℂ)*z^2+((2*x:ℝ):ℂ)*z^3+((1:ℝ):ℂ)*z^4
def P5 (x:ℝ) (z:ℂ) : ℂ := ((1-x:ℝ):ℂ)*z^0+((2*x-4*x^2:ℝ):ℂ)*z^1+((-(x+3*x^3):ℝ):ℂ)*z^2+((4*x^2:ℝ):ℂ)*z^3+((x-5*x^2:ℝ):ℂ)*z^4+((-2*x:ℝ):ℂ)*z^5
def R5 (x:ℝ) (z:ℂ) : ℂ := ((-2*x:ℝ):ℂ)*z^0+((x-5*x^2:ℝ):ℂ)*z^1+((4*x^2:ℝ):ℂ)*z^2+((-(x+3*x^3):ℝ):ℂ)*z^3+((2*x-4*x^2:ℝ):ℂ)*z^4+((1-x:ℝ):ℂ)*z^5
def P6 (x:ℝ) (z:ℂ) : ℂ := ((1:ℝ):ℂ)*z^0+((2*x:ℝ):ℂ)*z^1+((-(x+2*x^2):ℝ):ℂ)*z^2+((4*x^2:ℝ):ℂ)*z^3+((x-3*x^2-3*x^3:ℝ):ℂ)*z^4+((-(2*x+4*x^2):ℝ):ℂ)*z^5+((-x:ℝ):ℂ)*z^6
def R6 (x:ℝ) (z:ℂ) : ℂ := ((-x:ℝ):ℂ)*z^0+((-(2*x+4*x^2):ℝ):ℂ)*z^1+((x-3*x^2-3*x^3:ℝ):ℂ)*z^2+((4*x^2:ℝ):ℂ)*z^3+((-(x+2*x^2):ℝ):ℂ)*z^4+((2*x:ℝ):ℂ)*z^5+((1:ℝ):ℂ)*z^6

theorem P6_good (x:ℝ) (hx0:0≤x) (hx:x<1/3) (z:ℂ) (hz:‖z‖≤1) :
    Good (P6 x z) (R6 x z) := by
  have h0:Good (P0 x z) (R0 x z) := by norm_num [Good,P0,R0]
  have h1:Good (P1 x z) (R1 x z) := by
    apply good_lift (1-x) (2*x) ((1+x)*(1-3*x)) _ _ (P0 x z) (z^1*R0 x z)
    · rw [abs_of_nonneg (by positivity)]; linarith
    · exact mul_pos (by linarith) (by linarith)
    · exact good_pad _ _ _ _ hz h0
    · simp only [P1,R1,P0]; push_cast; ring
    · simp only [P1,R1,R0]; push_cast; ring
  have h2:Good (P2 x z) (R2 x z) := by
    apply good_lift 1 (-x) (1+x) _ _ (P1 x z) (z^1*R1 x z)
    · rw [abs_neg,abs_of_nonneg hx0]; linarith
    · positivity
    · exact good_pad _ _ _ _ hz h1
    · simp only [P2,R2,P1]; push_cast; ring
    · simp only [P2,R2,R1]; push_cast; ring
  have h4:Good (P4 x z) (R4 x z) := by
    apply good_lift 1 x (1-x^2) _ _ (P2 x z) (z^2*R2 x z)
    · rw [abs_of_nonneg hx0]; linarith
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr (show x≤1 by linarith))]
    · exact good_pad _ _ _ _ hz h2
    · simp only [P4,R4,P2]; push_cast; ring
    · simp only [P4,R4,R2]; push_cast; ring
  have h5:Good (P5 x z) (R5 x z) := by
    apply good_lift (1-x) (-2*x) ((1+x)*(1-3*x)) _ _ (P4 x z) (z^1*R4 x z)
    · rw [show -2*x= -(2*x:ℝ) by ring,abs_neg,abs_of_nonneg (by positivity)]
      linarith
    · exact mul_pos (by linarith) (by linarith)
    · exact good_pad _ _ _ _ hz h4
    · simp only [P5,R5,P4]; push_cast; ring
    · simp only [P5,R5,R4]; push_cast; ring
  apply good_lift 1 (-x) (1+x) _ _ (P5 x z) (z^1*R5 x z)
  · rw [abs_neg,abs_of_nonneg hx0]; linarith
  · positivity
  · exact good_pad _ _ _ _ hz h5
  · simp only [P6,R6,P5]; push_cast; ring
  · simp only [P6,R6,R5]; push_cast; ring

#print axioms P6_good
end
end A38FPI
