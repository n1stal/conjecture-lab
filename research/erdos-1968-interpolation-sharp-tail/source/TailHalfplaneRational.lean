module
public import TailHalfplaneKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open MeasureTheory Set Filter Finset Polynomial Complex Real
open scoped ENNReal Topology BigOperators Polynomial ComplexConjugate

/-- Ordinary rational Cauchy evaluation, including totalized poles, is measurable. -/
theorem cauchyTransform_measurable {n:ℕ} (a w:Fin n→ℝ) : Measurable (cauchyTransform a w) := by
  unfold cauchyTransform
  fun_prop

theorem cauchyTransform_analyticAt {n:ℕ} (a w:Fin n→ℝ) {z:ℂ}
    (hz:∀i,z≠(a i:ℂ)) : AnalyticAt ℂ (cauchyTransform a w) z := by
  unfold cauchyTransform
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hz i))

theorem cauchyTransform_im_real {n:ℕ} (a w:Fin n→ℝ) (y:ℝ) :
    (cauchyTransform a w (y:ℂ)).im=0 := by
  unfold cauchyTransform
  simp [Complex.im_sum,Complex.div_im,Complex.sub_im]

/-- A positive unit mass Cauchy transform maps the open upper half plane
strictly to the lower half plane, even with repeated or zero-weight nodes. -/
theorem cauchyTransform_im_neg {n:ℕ} (a w:Fin n→ℝ) (hw:∀i,0≤w i)
    (hsum:∑i,w i=1) {z:ℂ} (hz:0<z.im) : (cauchyTransform a w z).im<0 := by
  have hnon (i:Fin n) : z-(a i:ℂ)≠0 := by
    intro h
    have hi:=congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    linarith
  have hden (i:Fin n) : 0<Complex.normSq (z-(a i:ℂ)) := Complex.normSq_pos.mpr (hnon i)
  have he (i:Fin n) : ((w i:ℂ)/(z-(a i:ℂ))).im =
      -(w i*z.im / Complex.normSq (z-(a i:ℂ))) := by
    rw [Complex.div_im]
    simp [Complex.sub_im]
  have hex : ∃i,0<w i := by
    by_contra! hn
    have H : ∑i,w i≤0 := Finset.sum_nonpos fun i _=>hn i
    linarith
  obtain ⟨i,hi⟩:=hex
  have hp : 0<∑i,w i*z.im/Complex.normSq (z-(a i:ℂ)) :=
    Finset.sum_pos' (fun j _=>div_nonneg (mul_nonneg (hw j) hz.le) (hden j).le)
      ⟨i,mem_univ i,div_pos (mul_pos hi hz) (hden i)⟩
  unfold cauchyTransform
  rw [Complex.im_sum]
  simp_rw [he,Finset.sum_neg_distrib]
  linarith

/-- Denominator and numerator of the actual rational transform.  These
need not be reduced: repeated nodes and zero weights are allowed. -/
private def hpDenom {n:ℕ} (a:Fin n→ℝ) : ℂ[X] :=
  ∏ i:Fin n, (X-C (a i:ℂ))
private def hpNumer {n:ℕ} (a w:Fin n→ℝ) : ℂ[X] :=
  ∑ i:Fin n,C (w i:ℂ) * ∏ j∈(Finset.univ.erase i), (X-C (a j:ℂ))

private theorem hpDenom_eval {n:ℕ} (a:Fin n→ℝ) (z:ℂ) :
    (hpDenom a).eval z = ∏ i:Fin n,(z-(a i:ℂ)) := by
  simp [hpDenom,Polynomial.eval_prod]

private theorem hpDenom_eval_ne {n:ℕ} (a:Fin n→ℝ) {z:ℂ}
    (hz:∀i,z≠(a i:ℂ)) : (hpDenom a).eval z≠0 := by
  rw [hpDenom_eval]
  exact Finset.prod_ne_zero_iff.mpr fun i _=>sub_ne_zero.mpr (hz i)

private theorem hpNumer_eval {n:ℕ} (a w:Fin n→ℝ) (z:ℂ)
    (hz:∀i,z≠(a i:ℂ)) :
    (hpNumer a w).eval z=(hpDenom a).eval z*cauchyTransform a w z := by
  simp only [hpNumer,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X, hpDenom_eval,cauchyTransform,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun j=>z-(a j:ℂ)) (Finset.mem_univ i)
  rw [←hh]
  field_simp [sub_ne_zero.mpr (hz i)] <;> ring

/-- All real preimages of a level are finite, including all actual node
positions.  A nonzero complex polynomial clears the denominators; its
nonzeroness is certified at i by the strict imaginary sign above. -/
theorem cauchyTransform_level_finite {n:ℕ} (a w:Fin n→ℝ) (hw:∀i,0≤w i)
    (hsum:∑i,w i=1) (c:ℝ) :
    {y:ℝ | (cauchyTransform a w (y:ℂ)).re=c}.Finite := by
  let q : ℂ[X] := hpNumer a w - C (c:ℂ)*hpDenom a
  have hI (i:Fin n) : Complex.I≠(a i:ℂ) := by
    intro he
    have hi:=congrArg Complex.im he
    norm_num at hi
  have hq : q≠0 := by
    intro he
    have h := congrArg (Polynomial.eval Complex.I) he
    simp only [q,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_zero] at h
    rw [hpNumer_eval a w Complex.I hI] at h
    have hh : (hpDenom a).eval Complex.I*((cauchyTransform a w Complex.I)-(c:ℂ))=0 := by
      rw [mul_sub]
      rw [mul_comm ((hpDenom a).eval Complex.I) (c:ℂ)]
      exact h
    have hF := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hpDenom_eval_ne a hI))
    have him := congrArg Complex.im hF
    have hneg := cauchyTransform_im_neg a w hw hsum (z:=Complex.I) (by simp)
    simp only [Complex.ofReal_im] at him
    linarith
  have hroots : {y:ℝ | q.IsRoot (y:ℂ)}.Finite := by
    have H := Polynomial.finite_setOfPred_isRoot hq
    exact H.preimage Complex.ofReal_injective.injOn
  apply ((Set.finite_range a).union hroots).subset
  intro y hy
  by_cases hn:y∈Set.range a
  · exact Or.inl hn
  · right
    have hz : ∀i,(y:ℂ)≠(a i:ℂ) := by
      intro i he
      exact hn ⟨i,(Complex.ofReal_injective he).symm⟩
    have hF : cauchyTransform a w (y:ℂ)=(c:ℂ) := by
      apply Complex.ext
      · exact hy
      · simpa using cauchyTransform_im_real a w y
    change (hpNumer a w - C (c:ℂ)*hpDenom a).eval (y:ℂ)=0
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
      hpNumer_eval a w (y:ℂ) hz,hF]
    ring

end Erdos1968Tail
