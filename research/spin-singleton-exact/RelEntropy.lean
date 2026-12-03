import Variational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite-dimensional quantum relative entropy, spectral definition for positive definite
    A and B; no assumed trace normalization. -/
def relQ {A B : Sq n} (a : QSpec A) (b : QSpec B) : ℝ :=
  ∑ j,∑ i,a.val i * Complex.normSq (overlap a b j i) * (Real.log (a.val i) - Real.log (b.val j))

lemma overlap_mass {A B : Sq n} (a : QSpec A) (b : QSpec B) :
    ∑ j,∑ i,a.val i * Complex.normSq (overlap a b j i) = rt A := by
  rw [Finset.sum_comm,a.rt_eq]
  simp only [← Finset.mul_sum,normSq_col _ (overlap_left a b),mul_one]

lemma cross_trace {A B : Sq n} (a : QSpec A) (b : QSpec B) (f : ℝ → ℝ) :
    rt (A*b.map f) = ∑ j,∑ i,a.val i * Complex.normSq (overlap a b j i)*f (b.val j) := by
  let W := overlap a b
  have hh : a.Uᴴ * b.map f * a.U = Wᴴ * (rd (f ∘ b.val)) * W := by
    unfold QSpec.map W overlap
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [a.rt_mul,hh,rt_rd_mul]
  have hh' (i : n) : (Wᴴ*rd (f∘b.val)*W) i i =
      ∑ j, conj (W j i)*(f (b.val j) : ℂ)*W j i := by
    rw [Matrix.mul_apply]
    simp [mul_rd,Matrix.conjTranspose_apply]
  simp only [hh',Complex.re_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext j
  congr 1; ext i
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

lemma relQ_trace {A B : Sq n} (a : QSpec A) (b : QSpec B) :
    relQ a b = -entropyQ a - rt (A*b.map Real.log) := by
  have h : (∑ j,∑ i,a.val i * Complex.normSq (overlap a b j i) * Real.log (a.val i)) =
      -entropyQ a := by
    rw [Finset.sum_comm,entropyQ,← Finset.sum_neg_distrib]
    congr 1; ext i
    rw [← Finset.sum_mul,← Finset.mul_sum,normSq_col _ (overlap_left a b),mul_one]
    simp [Real.negMulLog]
  unfold relQ
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [h,← cross_trace a b]

lemma relQ_unitConj {A B : Sq n} (a : QSpec A) (b : QSpec B) (T : Sq n)
    (hL : Tᴴ*T=1) (hR : T*Tᴴ=1) :
    relQ (a.unitConj T hL hR) (b.unitConj T hL hR) = relQ a b := by
  rw [relQ,relQ]
  have hh : overlap (a.unitConj T hL hR) (b.unitConj T hL hR) = overlap a b := by
    simp only [overlap,QSpec.unitConj,Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,hL,one_mul]
  rw [hh]
  rfl

def curve {A B : Sq n} (a : QSpec A) (b : QSpec B) (s : ℝ) : ℝ :=
  ∑ j,∑ i,a.val i * Complex.normSq (overlap a b j i) *
    (Real.log ((1-s)*b.val j+s*a.val i) - Real.log (b.val j))

@[simp] lemma curve_zero {A B : Sq n} (a : QSpec A) (b : QSpec B) : curve a b 0 = 0 := by
  simp [curve]

@[simp] lemma curve_one {A B : Sq n} (a : QSpec A) (b : QSpec B) : curve a b 1 = relQ a b := by
  simp [curve,relQ]

lemma scalarCurveDeriv (a b w s : ℝ) (ha : 0<a) (hb : 0<b) (hs : s ∈ Set.Icc 0 1) :
    HasDerivAt (fun x => a*w*(Real.log ((1-x)*b+x*a)-Real.log b))
      (a*w*((a-b)/((1-s)*b+s*a))) s := by
  have h1 : HasDerivAt (fun x : ℝ => (1-x)*b+x*a) (a-b) s := by
    convert (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const b).add
      ((hasDerivAt_id s).mul_const a) using 1
    · funext x
      simp
    · ring
  have hd : 0 < (1-s)*b+s*a := by
    have h0 := hs.1
    have h2 := hs.2
    by_cases hh : s=0
    · simpa [hh] using hb
    · positivity
  exact ((h1.log hd.ne').sub_const (Real.log b)).const_mul (a*w)

lemma curve_deriv_raw {A B : Sq n} (a : QSpec A) (b : QSpec B)
    (ha : ∀ i,0<a.val i) (hb : ∀ j,0<b.val j) (s : ℝ) (hs : s∈Set.Icc 0 1) :
    HasDerivAt (curve a b)
      (∑ j,∑ i,a.val i*Complex.normSq (overlap a b j i)*
          ((a.val i-b.val j)/((1-s)*b.val j+s*a.val i))) s := by
  unfold curve
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro i _
  exact scalarCurveDeriv _ _ _ _ (ha i) (hb j) hs

lemma scalarCurveSlope (a b w s : ℝ) (ha : 0<a) (hb : 0<b) (hs0 : 0≤s) (hs1 : s<1) :
    a*w*((a-b)/((1-s)*b+s*a)) =
      (a^2*w/(b+s/(1-s)*a))/(1-s)^2 - a*w/(1-s) := by
  have hc : 0<1-s := by linarith
  have hd : 0 < (1-s)*b+s*a := by positivity
  have he : 0 < b+s/(1-s)*a := by positivity
  field_simp [hc.ne',hd.ne',he.ne']
  ring

lemma curve_deriv {A B : Sq n} (a : QSpec A) (b : QSpec B)
    (ha : ∀ i,0<a.val i) (hb : ∀ j,0<b.val j)
    (s : ℝ) (hs0 : 0≤s) (hs1 : s<1) :
    HasDerivAt (curve a b) (slope (s/(1-s)) a b/(1-s)^2 - rt A/(1-s)) s := by
  convert curve_deriv_raw a b ha hb s ⟨hs0,hs1.le⟩ using 1
  simp_rw [scalarCurveSlope _ _ _ _ (ha _) (hb _) hs0 hs1,
    Finset.sum_sub_distrib,← Finset.sum_div]
  rw [← overlap_mass a b,slope]

theorem relQ_joint_convex {k : Type*} [Fintype k] (p : k→ℝ) (hp : ∀ i,0≤p i)
    (A B : k→Sq n) (a : ∀ i,QSpec (A i)) (b : ∀ i,QSpec (B i))
    (ha : ∀ i j,0<(a i).val j) (hb : ∀ i j,0<(b i).val j)
    (aa : QSpec (∑i,p i•A i)) (bb : QSpec (∑i,p i•B i))
    (haa : ∀ j,0<aa.val j) (hbb : ∀ j,0<bb.val j) :
    relQ aa bb ≤ ∑ i,p i * relQ (a i) (b i) := by
  let g (s : ℝ) := (∑ i,p i*curve (a i) (b i) s) - curve aa bb s
  have HC : ContinuousOn g (Set.Icc 0 1) := by
    apply ContinuousOn.sub
    · apply continuousOn_finsetSum
      intro i _
      exact continuousOn_const.mul (fun s hs => (curve_deriv_raw (a i) (b i) (ha i) (hb i) s hs).continuousAt.continuousWithinAt)
    · exact fun s hs => (curve_deriv_raw aa bb haa hbb s hs).continuousAt.continuousWithinAt
  have HD (s : ℝ) (hs0 : 0≤s) (hs1 : s<1) :
      HasDerivAt g
        ((∑ i,p i*slope (s/(1-s)) (a i) (b i) - slope (s/(1-s)) aa bb)/(1-s)^2) s := by
    have hs : HasDerivAt (fun x => ∑ i,p i*curve (a i) (b i) x)
        (∑ i,p i*(slope (s/(1-s)) (a i) (b i)/(1-s)^2-rt (A i)/(1-s))) s := by
      apply HasDerivAt.fun_sum
      intro i _
      exact (curve_deriv (a i) (b i) (ha i) (hb i) s hs0 hs1).const_mul (p i)
    convert hs.sub (curve_deriv aa bb haa hbb s hs0 hs1) using 1
    simp only [mul_sub,Finset.sum_sub_distrib,← mul_div_assoc,← Finset.sum_div,rt_sum,rt_smul]
    ring
  have HM : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) HC ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (HD s hs.1.le hs.2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(HD s hs.1.le hs.2).deriv]
      apply div_nonneg _ (sq_nonneg _)
      apply sub_nonneg.mpr
      apply slope_convex p hp A B a b ha hb aa bb haa hbb
      exact div_nonneg hs.1.le (by linarith [hs.2])
  have hfinal := HM (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show (1:ℝ) ∈ Set.Icc 0 1 by simp) (by norm_num)
  simpa [g,sub_nonneg] using hfinal

#print axioms relQ_joint_convex
#print axioms relQ_trace
end
end SpinEntropy
