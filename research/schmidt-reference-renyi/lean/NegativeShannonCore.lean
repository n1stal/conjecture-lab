module
public import NegativeMomentContinuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The exact logarithmic moment at order one. Squared Walsh moment
cancellation removes the potentially singular logarithm of t. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical Topology
open Filter
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-- Parseval on the literal binary character group. -/
lemma vectorWalsh_square_sum {n} (g : H n → ℝ) :
    (∑ h : H n, (vectorWalsh g h)^2) =
      (Fintype.card (H n):ℝ) * ∑ x : H n, (g x)^2 := by
  classical
  calc
    (∑ h : H n, (vectorWalsh g h)^2) =
      ∑ h : H n, ∑ x : H n, ∑ y : H n,
        (g x * g y) * char h (x+y) := by
      apply Finset.sum_congr rfl
      intro h _
      unfold vectorWalsh
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [char_add_right]
      ring
    _ = ∑ x : H n, ∑ y : H n,
      (g x * g y) * (∑ h : H n, char h (x+y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hz (y : H n) : x+y=0 ↔ y=x := by
        constructor
        · intro h
          calc
            y = 0+y := by simp
            _ = (x+y)+y := by rw [h]
            _ = x := h_add_flip x y
        · intro h; rw [h, h_self]
      simp_rw [char_orthog, hz, mul_ite, mul_zero]
      simp [pow_two, mul_comm, mul_left_comm, mul_assoc]

/-- The total square moment is determined solely by the norm; this is
the exact cancellation needed at the Shannon order. -/
theorem absWalshMoment_two {n} (f : H n → ℝ) :
    absWalshMoment f 2 = (Fintype.card (H n):ℝ) * (normSq f)^2 := by
  classical
  have ha (a : H n) :
      (∑ h : H n, (walshAF f a h)^2) =
      (Fintype.card (H n):ℝ) * (∑ x : H n, (f x * f (x+a))^2) :=
    vectorWalsh_square_sum (fun x => f x * f (x+a))
  have hshift (x : H n) : (∑ a : H n, (f (x+a))^2) = normSq f :=
    Equiv.sum_comp (Equiv.addLeft x) (fun a => (f a)^2)
  calc
    absWalshMoment f 2 = ∑ a : H n, ∑ h : H n, (walshAF f a h)^2 := by
      unfold absWalshMoment
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro h _
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    _ = (Fintype.card (H n):ℝ) *
        ∑ a : H n, ∑ x : H n, (f x)^2 * (f (x+a))^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [ha]
      simp only [mul_pow]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hshift, ← Finset.sum_mul]
      change normSq f * normSq f = (normSq f)^2
      ring

/-- The continuous even test whose expectation gives Shannon stabilizer entropy. -/
def logTest (x : ℝ) : ℝ := x^2 * Real.log (x^2)

@[simp] lemma logTest_zero : logTest 0 = 0 := by simp [logTest]
lemma logTest_even (x : ℝ) : logTest (-x) = logTest x := by
  unfold logTest
  rw [neg_sq]
lemma logTest_abs (x : ℝ) : logTest |x| = logTest x := by
  unfold logTest
  rw [sq_abs]
lemma logTest_mul (x y : ℝ) :
    logTest (x*y) = x^2 * logTest y + logTest x * y^2 := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  unfold logTest
  rw [mul_pow, Real.log_mul (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)]
  ring

lemma logTest_continuous : Continuous logTest :=
  Real.continuous_mul_log.comp (continuous_pow 2)

lemma diffN_six_zero_even (F : ℝ → ℝ) (he : ∀x, F (-x)=F x) :
    diffN 6 F 0 = 2*F 6 - 12*F 4 + 30*F 2 - 20*F 0 := by
  have h2 := he 2
  have h4 := he 4
  have h6 := he 6
  norm_num [diffN, h2, h4, h6] <;> ring

/-- Small exact Shannon witness: the sixth centered difference at zero
is 48(log 27−log 256), which is strictly negative. -/
theorem diffN_logTest_six : diffN 6 logTest 0 < 0 := by
  rw [diffN_six_zero_even logTest logTest_even, logTest_zero, mul_zero, sub_zero]
  have h2 : logTest 2 = 8*Real.log 2 := by
    unfold logTest
    rw [Real.log_pow]
    norm_num
    <;> ring
  have h4 : logTest 4 = 64*Real.log 2 := by
    unfold logTest
    rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    <;> ring
  have h6 : logTest 6 = 72*(Real.log 2+Real.log 3) := by
    unfold logTest
    rw [Real.log_pow, show (6:ℝ)=2*3 by norm_num,
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
    norm_num
    <;> ring
  rw [h2,h4,h6]
  have h : Real.log ((3:ℝ)^3) < Real.log ((2:ℝ)^8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

/-- The log moment on actual ambiguity coefficients. -/
def walshLogMoment {n} (f:H n→ℝ) : ℝ :=
  ∑ a : H n, ∑ h : H n, logTest (walshAF f a h)

def dcLogMoment {n} (f:H n→ℝ) : ℝ :=
  ∑ a : H n, logTest (walshAF f a 0)

def nonDCLogMoment {n} (f:H n→ℝ) : ℝ :=
  ∑ h : H n, if h=0 then 0 else ∑ a : H n, logTest (walshAF f a h)

lemma walshLogMoment_split {n} (f:H n→ℝ) :
    walshLogMoment f = dcLogMoment f+nonDCLogMoment f := by
  classical
  unfold walshLogMoment dcLogMoment nonDCLogMoment
  rw [Finset.sum_comm]
  have he (h : H n) :
      (∑ a : H n, logTest (walshAF f a h)) =
      (if h=0 then (∑ a : H n, logTest (walshAF f a 0)) else 0) +
      (if h=0 then 0 else ∑ a : H n, logTest (walshAF f a h)) := by
    by_cases hz : h=0 <;> simp [hz]
  calc
    _ = ∑ h : H n,
        ((if h=0 then (∑a:H n,logTest (walshAF f a 0)) else 0)+
        (if h=0 then 0 else ∑a:H n,logTest (walshAF f a h))) :=
      Finset.sum_congr rfl (fun h _ => he h)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

def scaledLogNonDC {n} (g:H n→ℝ) (t:ℝ) : ℝ :=
  ∑ h : H n, if h=0 then 0 else
    ∑ a : H n, logTest (lead g a h+t*walshAF g a h)

def scaledLogDiff {n} (g gp:H n→ℝ) (t:ℝ) : ℝ :=
  scaledLogNonDC g t - scaledLogNonDC gp t

lemma scaledLogNonDC_continuous {n} (g:H n→ℝ) :
    Continuous (scaledLogNonDC g) := by
  classical
  unfold scaledLogNonDC
  refine continuous_finsetSum Finset.univ ?_
  intro h _
  by_cases hz:h=0
  · simp only [hz,ite_true]
    exact continuous_const
  · simp only [ite_eq_right hz]
    refine continuous_finsetSum Finset.univ ?_
    intro a _
    exact logTest_continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))

lemma scaledLogDiff_continuous {n} (g gp:H n→ℝ) :
    Continuous (scaledLogDiff g gp) :=
  (scaledLogNonDC_continuous g).sub (scaledLogNonDC_continuous gp)

private lemma abs_rpow_two (x:ℝ) : |x|^(2:ℝ)=x^2 := by
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]

lemma nonDCLog_factor {n} (g:H n→ℝ) (t:ℝ) :
    nonDCLogMoment (perturbed g t) =
      t^2 * scaledLogNonDC g t + logTest t * scaledNonDC g 2 t := by
  classical
  unfold nonDCLogMoment scaledLogNonDC scaledNonDC
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hz:h=0
  · simp [hz]
  · rw [ite_eq_right hz,ite_eq_right hz,ite_eq_right hz,
        Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [walsh_perturbed,ite_eq_right hz,zero_add,
      show t*lead g a h+t^2*walshAF g a h =
        t*(lead g a h+t*walshAF g a h) by ring,
      logTest_mul,abs_rpow_two]

/-- Exact logarithmic cancellation for lifts with the same perturbed norm.
The common t^2 log(t^2) term has zero difference by Parseval. -/
theorem walshLogMoment_lift_factor {n} (u v vp:H n→ℝ)
    (hv:∀a,autoCorr vp a=autoCorr v a∨autoCorr vp a=-autoCorr v a)
    (t:ℝ)(ht:0<t)
    (hNorm:normSq (perturbed (liftWith u v) t)=
      normSq (perturbed (liftWith u vp) t)) :
    walshLogMoment (perturbed (liftWith u v) t)-
      walshLogMoment (perturbed (liftWith u vp) t) =
      t^2*scaledLogDiff (liftWith u v) (liftWith u vp) t := by
  have hdc : dcLogMoment (perturbed (liftWith u v) t) =
      dcLogMoment (perturbed (liftWith u vp) t) :=
    dc_test_eq u v vp hv t logTest
  have h2 : absWalshMoment (perturbed (liftWith u v) t) 2 =
      absWalshMoment (perturbed (liftWith u vp) t) 2 := by
    rw [absWalshMoment_two,absWalshMoment_two,hNorm]
  have hs := absWalshMoment_lift_factor u v vp hv 2 t ht.le
  rw [h2,sub_self,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hs
  have hd : scaledDiff (liftWith u v) (liftWith u vp) 2 t=0 :=
    (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero 2 ht.ne')
  have hscale : scaledNonDC (liftWith u v) 2 t =
      scaledNonDC (liftWith u vp) 2 t := sub_eq_zero.mp hd
  rw [walshLogMoment_split,walshLogMoment_split,hdc,
      nonDCLog_factor,nonDCLog_factor,hscale,scaledLogDiff]
  ring

/-- At t=0, the log leading gap differs from the original vector Walsh
log gap by exactly the positive scale 16 times half the group size. -/
theorem scaledLogDiff_zero_lift {n} (u v vp:H n→ℝ)
    (hV:(∑x:H n,(v x)^2)=(∑x:H n,(vp x)^2)) :
    scaledLogDiff (liftWith u v) (liftWith u vp) 0 =
      ((Fintype.card (H (n+1)):ℝ)/2*16) *
      ((∑h:H n,logTest (vectorWalsh v h))-
        ∑h:H n,logTest (vectorWalsh vp h)) := by
  have he : (∑h:H n,(vectorWalsh v h)^2)=
      ∑h:H n,(vectorWalsh vp h)^2 := by
    rw [vectorWalsh_square_sum,vectorWalsh_square_sum,hV]
  have h0 : scaledLogDiff (liftWith u v) (liftWith u vp) 0 =
      (Fintype.card (H (n+1)):ℝ)/2 *
      ((∑h:H n,logTest (4*vectorWalsh v h))-
        ∑h:H n,logTest (4*vectorWalsh vp h)) := by
    unfold scaledLogDiff scaledLogNonDC
    simp only [zero_mul,add_zero]
    exact lead_lift_difference u v vp logTest
  rw [h0]
  simp_rw [logTest_mul (4:ℝ),Finset.sum_add_distrib,←Finset.mul_sum]
  rw [he]
  norm_num
  <;> ring

/-- Continuity at zero transfers a strict negative log gap to the
actual nonzero perturbations, using the exact norm equality. -/
theorem walshLogMoment_lift_lt_near {n} (u v vp:H n→ℝ)
    (hv:∀a,autoCorr vp a=autoCorr v a∨autoCorr vp a=-autoCorr v a)
    (hV:(∑x:H n,(v x)^2)=(∑x:H n,(vp x)^2))
    (hNorm:∀t:ℝ,normSq (perturbed (liftWith u v) t)=
      normSq (perturbed (liftWith u vp) t))
    (hW:(∑h:H n,logTest (vectorWalsh v h))<
      ∑h:H n,logTest (vectorWalsh vp h)) :
    ∃δ:ℝ,0<δ∧∀t:ℝ,0<t→t<δ→
      walshLogMoment (perturbed (liftWith u v) t) <
      walshLogMoment (perturbed (liftWith u vp) t) := by
  have hc : 0<(Fintype.card (H (n+1)):ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H (n+1))⟩)
  have hg : scaledLogDiff (liftWith u v) (liftWith u vp) 0 < 0 := by
    rw [scaledLogDiff_zero_lift u v vp hV]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hW)
  have hcont : ContinuousAt (scaledLogDiff (liftWith u v) (liftWith u vp)) (0:ℝ) :=
    (scaledLogDiff_continuous _ _).continuousAt
  have hz : ContinuousAt (fun _:ℝ=>(0:ℝ)) (0:ℝ) := continuousAt_const
  have he : ∀ᶠ t:ℝ in 𝓝 0, scaledLogDiff (liftWith u v) (liftWith u vp) t<0 :=
    hcont.eventually_lt hz hg
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  have ht' : dist t 0 < δ := by rw [Real.dist_0_eq_abs,abs_of_pos ht];exact htd
  apply sub_neg.mp
  rw [walshLogMoment_lift_factor u v vp hv t ht (hNorm t)]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht) (hs ht')

#print axioms vectorWalsh_square_sum
#print axioms absWalshMoment_two
#print axioms diffN_logTest_six
#print axioms walshLogMoment_lift_factor
#print axioms walshLogMoment_lift_lt_near
end E27
end
