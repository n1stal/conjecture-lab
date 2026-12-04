module

/- Actual real normalized F, exact inner-interference identity and a
negative quadratic form of its recovered Weyl kernel.
Source-only draft: strict replay remains required. -/
public import InnerProof.InnerCrossInterference
public import InnerProof.InnerSigns
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ContDiff ComplexConjugate
namespace InnerInterference

def W3 (i j : Fin 3) (z : Phase) : ℂ := W (wave i) (wave j) z

def signedSum (z : Phase) : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, sign i j*W3 i j z

def Fcomplex (z : Phase) : ℂ := (1/3:ℂ)*signedSum z

def F (z : Phase) : ℝ := (Fcomplex z).re

theorem signedSum_integrable : Integrable signedSum := by
  unfold signedSum
  apply integrable_finsetSum _ (fun i _ => ?_)
  exact integrable_finsetSum _ (fun j _ => (W_integrable (wave i) (wave j)).const_mul
    (sign i j))

theorem Fcomplex_integrable : Integrable Fcomplex :=
  signedSum_integrable.const_mul _

theorem F_integrable : Integrable F := Fcomplex_integrable.re

theorem signedSum_star (x p : ℝ) :
    star (signedSum (x,p))=signedSum (x,p) := by
  unfold signedSum
  simp only [star_sum,star_mul,sign_star,W3,W_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sign_symm j i]
  ring

theorem F_cast (z : Phase) : (F z : ℂ)=Fcomplex z := by
  rcases z with ⟨x,p⟩
  have h : star (Fcomplex (x,p))=Fcomplex (x,p) := by
    unfold Fcomplex
    simp [star_mul,signedSum_star,mul_comm]
  have hi := congrArg Complex.im h
  apply Complex.ext
  · rfl
  · change 0=(Fcomplex (x,p)).im
    change -(Fcomplex (x,p)).im=(Fcomplex (x,p)).im at hi
    linarith

theorem signedSum_reflect (x p : ℝ) :
    signedSum (x,-p)=signedSum (x,p) := by
  unfold signedSum
  simp only [W3,W_reflect]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sign_symm j i]

theorem F_even (x p : ℝ) : F (x,-p)=F (x,p) := by
  simp [F,Fcomplex,signedSum_reflect]

theorem F_mass : (∫ z : Phase, F z)=1 := by
  change (∫ z : Phase, RCLike.re (Fcomplex z))=1
  rw [integral_re Fcomplex_integrable]
  have hm : (∫ z : Phase, Fcomplex z)=1 := by
    unfold Fcomplex signedSum
    rw [integral_const_mul]
    have hterm (i j : Fin 3) : Integrable (fun z : Phase => sign i j*W3 i j z) :=
      (W_integrable (wave i) (wave j)).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
    have he : ∀ i : Fin 3,
        (∫ z : Phase, ∑ j : Fin 3, sign i j*W3 i j z) =
          ∑ j : Fin 3, sign i j*(if i=j then 1 else 0) := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp_rw [integral_const_mul,W3,W_mass]
    simp_rw [he]
    norm_num [Fin.sum_univ_three,sign]
  rw [hm]
  rfl

theorem Fcomplex_fibre_integrable (x : ℝ) :
    Integrable (fun p : ℝ => Fcomplex (x,p)) := by
  apply Integrable.const_mul
  apply integrable_finsetSum _ (fun i _ => ?_)
  exact integrable_finsetSum _ (fun j _ => (W_fibre_integrable (wave i) (wave j) x).const_mul
    (sign i j))

theorem F_fibre_integrable (x : ℝ) :
    Integrable (fun p : ℝ => F (x,p)) := (Fcomplex_fibre_integrable x).re

theorem signedSum_conv_expand (z : Phase) :
    convolution signedSum signedSum z =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        sign i j*sign k l*convolution (W3 i j) (W3 k l) z := by
  have hterm : ∀ i j k l : Fin 3,
      Integrable (fun w : Phase => sign i j*sign k l*(W3 i j w*W3 k l (z-w))) := by
    intro i j k l
    exact (W_conv_integrable (wave i) (wave j) (wave k) (wave l) z).const_mul _
  unfold convolution signedSum
  have hp : ∀ w : Phase,
      (∑ i : Fin 3, ∑ j : Fin 3,sign i j*W3 i j w)*
      (∑ k : Fin 3, ∑ l : Fin 3,sign k l*W3 k l (z-w)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        sign i j*sign k l*(W3 i j w*W3 k l (z-w)) := by
    intro w
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hterm i j k l))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hterm i j k l)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hterm i j k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hterm i j k l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_const_mul]

theorem signedSum_interference (z : Phase) :
    convolution signedSum signedSum z =
      (tau:ℂ)/4 * (signedSum (z.1/2,z.2/2))^2 := by
  let w := fun i j : Fin 3 => W3 i j (z.1/2,z.2/2)
  have he := crossed_sign_sum w (fun i j k l h => W_disjoint i j k l _ h)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        sign i j*sign k l*convolution (W3 i j) (W3 k l) z :=
      signedSum_conv_expand z
    _ = (tau:ℂ)/4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        sign i j*sign k l*(w k j*w i l)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      unfold w W3
      rw [W_cross_convolution]
      ring
    _ = _ := by rw [he]; rfl

theorem Fcomplex_interference (z : Phase) :
    convolution Fcomplex Fcomplex z =
      (tau:ℂ)/4 * (Fcomplex (z.1/2,z.2/2))^2 := by
  have hs : convolution Fcomplex Fcomplex z =
      (1/3:ℂ)^2*convolution signedSum signedSum z := by
    unfold convolution Fcomplex
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    ring
  rw [hs,signedSum_interference]
  unfold Fcomplex
  ring

theorem F_convolution_integrable (z : Phase) :
    Integrable (fun w : Phase => F w*F (z-w)) := by
  have hterm : ∀ i j k l : Fin 3,
      Integrable (fun w : Phase => sign i j*sign k l*(W3 i j w*W3 k l (z-w))) := by
    intro i j k l
    exact (W_conv_integrable (wave i) (wave j) (wave k) (wave l) z).const_mul _
  have hs : Integrable (fun w : Phase => Fcomplex w*Fcomplex (z-w)) := by
    have hI : Integrable (fun w : Phase => (1/3:ℂ)^2 *
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          sign i j*sign k l*(W3 i j w*W3 k l (z-w))) :=
      (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ =>
          hterm i j k l))))).const_mul _
    convert hI using 1
    ext w
    unfold Fcomplex signedSum
    simp only [Fin.sum_univ_three]
    ring
  have hr := hs.re
  have he : (fun w : Phase => RCLike.re (Fcomplex w*Fcomplex (z-w))) =
      (fun w : Phase => F w*F (z-w)) := by
    funext w
    rw [← F_cast w,← F_cast (z-w)]
    change Complex.re ((F w:ℂ)*(F (z-w):ℂ)) = _
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  rw [he] at hr
  exact hr

/-- Literal equation F*F=2π L₂[F²], on all real phase points. -/
theorem F_inner_identity (z : Phase) :
    (∫ w : Phase, F w*F (z-w)) =
      (2*Real.pi)/4 * F (z.1/2,z.2/2)^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  simp_rw [F_cast]
  simpa [convolution,tau] using Fcomplex_interference z

/-- The paper's inverse Weyl convention uses negative-sign Wigner and positive
sign in the inverse. The actual F is even, so the kernel equals the inverse
of our positive-sign decomposition. -/
def inverseKernel (G : Phase → ℝ) (u v : ℝ) : ℂ :=
  ∫ p : ℝ, phaseExp (p*(u-v))*(G ((u+v)/2,p):ℂ)

theorem inverse_F (u v : ℝ) :
    inverseKernel F u v =
      (1/3:ℂ)*∑ i : Fin 3, ∑ j : Fin 3,sign i j*wave i u*wave j v := by
  let x := (u+v)/2
  let J : ℝ → ℂ := fun p => phaseExp (-(p*(u-v)))*Fcomplex (x,p)
  have hI : ∀ i j : Fin 3, Integrable (fun p : ℝ =>
      sign i j*(phaseExp (-(p*(u-v)))*W3 i j (x,p))) := by
    intro i j
    apply Integrable.const_mul
    apply (W_fibre_integrable (wave i) (wave j) x).bdd_mul (c:=1)
    · exact (phaseExp_continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun _ => by simp)
  calc
    _ = ∫ p : ℝ, J ((-1:ℝ)*p+0) := by
      unfold inverseKernel J
      apply integral_congr_ae
      filter_upwards with p
      simp only [neg_one_mul,add_zero,neg_mul,neg_neg,one_mul,← F_cast,F_even,x]
    _ = ∫ p : ℝ, J p := by rw [integral_affine]; norm_num
    _ = (1/3:ℂ)*∫ p : ℝ, ∑ i : Fin 3, ∑ j : Fin 3,
        sign i j*(phaseExp (-(p*(u-v)))*W3 i j (x,p)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      unfold J Fcomplex signedSum
      simp only [Finset.mul_sum]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      change _ * (∫ p : ℝ, phaseExp (-(p*(u-v))) * W (wave i) (wave j) ((u+v)/2,p))=_
      rw [inverseW]
      ring

/-- Actual compact smooth L² test function. -/
def testWave : Wave where
  f x := ∑ i : Fin 3, negVector i*wave i x
  smooth := by
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (wave i).smooth
  compact := by
    apply compact_of_radius _ 31
    intro x hx
    have hc : ∀ i : Fin 3, |center i|≤30 := by
      intro i
      fin_cases i <;> norm_num [center]
    have hz : ∀ i : Fin 3, wave i x=0 := by
      intro i
      apply wave_zero i
      have hd := abs_sub_le x (center i) (0:ℝ)
      simp only [sub_zero] at hd
      rw [Real.norm_eq_abs] at hx
      linarith [hc i]
    simp [hz]

theorem test_star (x : ℝ) : star (testWave x)=testWave x := by
  simp [testWave,star_sum,star_mul,wave_real,mul_comm]

theorem test_dot_integrable (i : Fin 3) :
    Integrable (fun x : ℝ => testWave x*wave i x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact testWave.smooth.continuous.mul (wave i).smooth.continuous
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center i) 1)
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    by_contra! h
    exact hx (by change testWave x*wave i x=0;rw [wave_zero i h.le,mul_zero])

theorem test_dot (i : Fin 3) :
    (∫ x : ℝ, testWave x*wave i x)=negVector i := by
  have hterm : ∀ j : Fin 3,
      Integrable (fun x : ℝ => negVector j*(wave j x*wave i x)) :=
    fun j => (wave_dot_integrable j i).const_mul _
  change (∫ x : ℝ, (∑ j : Fin 3,negVector j*wave j x)*wave i x)=_
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun j _ => hterm j)]
  simp_rw [integral_const_mul,wave_orthogonal]
  fin_cases i <;> norm_num [Fin.sum_univ_three,negVector]

/-- Actual inverse-Weyl quadratic form; every PSD operator with this kernel
must make its real part nonnegative on every compact smooth wave. -/
def weylQuadratic (G : Phase → ℝ) (a : Wave) : ℂ :=
  ∫ u : ℝ, ∫ v : ℝ, star (a u)*inverseKernel G u v*a v

def WeylPositive (G : Phase → ℝ) : Prop :=
  ∀ a : Wave, 0 ≤ (weylQuadratic G a).re

theorem negative_weyl_quadratic :
    weylQuadratic F testWave=-1 := by
  have hD : ∀ u : ℝ, (∫ v : ℝ,
      star (testWave u)*inverseKernel F u v*testWave v) =
      (1/3:ℂ)*∑ i : Fin 3, ∑ j : Fin 3,
        sign i j*(testWave u*wave i u)*negVector j := by
    intro u
    simp_rw [test_star,inverse_F]
    have hp : ∀ v : ℝ,
        testWave u*((1/3:ℂ)*∑ i : Fin 3, ∑ j : Fin 3,
          sign i j*wave i u*wave j v)*testWave v =
        (1/3:ℂ)*∑ i : Fin 3, ∑ j : Fin 3,
          (sign i j*(testWave u*wave i u))*(testWave v*wave j v) := by
      intro v
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hp]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (test_dot_integrable j).const_mul _))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (test_dot_integrable j).const_mul _)]
    simp_rw [integral_const_mul,test_dot]
  unfold weylQuadratic
  simp_rw [hD]
  rw [integral_const_mul]
  have hp : ∀ u : ℝ, (∑ i : Fin 3, ∑ j : Fin 3,
      sign i j*(testWave u*wave i u)*negVector j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
      (sign i j*negVector j)*(testWave u*wave i u) := by
    intro u
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (test_dot_integrable i).const_mul _))]
  have hInner : ∀ i : Fin 3,
      (∫ u : ℝ, ∑ j : Fin 3,
        (sign i j*negVector j)*(testWave u*wave i u)) =
        ∑ j : Fin 3, (sign i j*negVector j)*negVector i := by
    intro i
    rw [integral_finsetSum _ (fun j _ => (test_dot_integrable i).const_mul _)]
    simp_rw [integral_const_mul,test_dot]
  simp_rw [hInner]
  calc
    _ = (1/3:ℂ)*∑ i : Fin 3, ∑ j : Fin 3,sign i j*negVector i*negVector j := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = -1 := negative_evaluation

theorem inverse_F_fibre_integrable (u v : ℝ) :
    Integrable (fun p : ℝ =>
      phaseExp (p*(u-v))*(F ((u+v)/2,p):ℂ)) := by
  simp_rw [F_cast]
  apply (Fcomplex_fibre_integrable ((u+v)/2)).bdd_mul (c:=1)
  · exact (phaseExp_continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun _ => by simp)

theorem negative_test_joint_integrable :
    Integrable (fun z : Phase =>
      star (testWave z.1)*inverseKernel F z.1 z.2*testWave z.2) := by
  have hTerm : ∀ i j : Fin 3, Integrable (fun z : Phase =>
      sign i j*((testWave z.1*wave i z.1)*(testWave z.2*wave j z.2))) := by
    intro i j
    rw [Measure.volume_eq_prod]
    exact ((test_dot_integrable i).mul_prod (test_dot_integrable j)).const_mul _
  have hSum : Integrable (fun z : Phase => (1/3:ℂ)*
      ∑ i : Fin 3, ∑ j : Fin 3,
        sign i j*((testWave z.1*wave i z.1)*(testWave z.2*wave j z.2))) :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => hTerm i j))).const_mul _
  convert hSum using 1
  ext z
  rw [test_star,inverse_F]
  simp only [Fin.sum_univ_three]
  ring

theorem F_nonphysical : ¬ WeylPositive F := by
  intro h
  have hh := h testWave
  rw [negative_weyl_quadratic] at hh
  norm_num at hh

/-- Negative answer to Van Herstraeten--Cerf, PRA 112, 062207 (2025),
Appendix B. It concerns the actual real normalized phase function, actual
Lebesgue convolution, and actual inverse-Weyl positivity, not a finite proxy. -/
theorem actual_inner_counterexample :
    ∃ G : Phase → ℝ,
      Integrable G ∧
      (∫ z : Phase,G z)=1 ∧
      (∀ x : ℝ, Integrable (fun p : ℝ => G (x,p))) ∧
      (∀ z : Phase, Integrable (fun w : Phase => G w*G (z-w))) ∧
      (∀ z : Phase, (∫ w : Phase,G w*G (z-w))=
        (2*Real.pi)/4 * G (z.1/2,z.2/2)^2) ∧
      (∀ u v : ℝ, Integrable (fun p : ℝ =>
        phaseExp (p*(u-v))*(G ((u+v)/2,p):ℂ))) ∧
      (∃ a : Wave,
        Integrable (fun z : Phase => star (a z.1)*inverseKernel G z.1 z.2*a z.2) ∧
        weylQuadratic G a = -1) ∧
      ¬ WeylPositive G :=
  ⟨F,F_integrable,F_mass,F_fibre_integrable,F_convolution_integrable,
    F_inner_identity,inverse_F_fibre_integrable,
    ⟨testWave,negative_test_joint_integrable,negative_weyl_quadratic⟩,
    F_nonphysical⟩

#print axioms actual_inner_counterexample

end InnerInterference
