module
public import ESSBernoulliMoments

@[expose] public section
noncomputable section
namespace ESS1967
open BenkoskiErdos1974 Finset
open scoped BigOperators Classical

theorem eventProb_nonneg {P:Finset ℕ}{a:ℕ→ℝ}
    (ha:∀p∈P,0≤a p∧a p≤1)(E:Finset ℕ→Prop) :
    0≤eventProb P a E := by
  rw [←sampleAvg_const P a 0]
  apply sampleAvg_mono ha
  intro S _
  by_cases h:E S <;> simp [h]

theorem eventProb_or_le {P:Finset ℕ}{a:ℕ→ℝ}
    (ha:∀p∈P,0≤a p∧a p≤1)(E F:Finset ℕ→Prop) :
    eventProb P a (fun S=>E S∨F S)≤eventProb P a E+eventProb P a F := by
  unfold eventProb
  rw [←sampleAvg_add]
  apply sampleAvg_mono ha
  intro S _
  by_cases he:E S <;> by_cases hf:F S <;> simp [he,hf] <;> norm_num

theorem eventProb_diff_lower {P:Finset ℕ}{a:ℕ→ℝ}
    (ha:∀p∈P,0≤a p∧a p≤1)(E F:Finset ℕ→Prop) :
    eventProb P a E-eventProb P a F≤eventProb P a (fun S=>E S∧¬F S) := by
  apply sub_le_iff_le_add.mpr
  unfold eventProb
  rw [←sampleAvg_add]
  apply sampleAvg_mono ha
  intro S _
  by_cases he:E S <;> by_cases hf:F S <;> simp [he,hf] <;> norm_num

/-- Markov on the exact square gives the finite two-sided Chebyshev estimate. -/
theorem eventProb_markov_center_sq (P:Finset ℕ)(a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1)(d:ℝ)(hd:0<d) :
    eventProb P a (fun S=>d≤|bernoulliCenter P a S|)≤bernoulliVariance P a/d^2 := by
  have h :
      sampleAvg P a (fun S=>d^2*eventIndicator (d≤|bernoulliCenter P a S|))≤
      sampleAvg P a (fun S=>bernoulliCenter P a S^2) := by
    apply sampleAvg_mono ha
    intro S _
    by_cases he:d≤|bernoulliCenter P a S|
    · rw [eventIndicator_pos he,mul_one,←sq_abs (bernoulliCenter P a S)]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0≤|bernoulliCenter P a S|+d by positivity)]
    · rw [eventIndicator_neg he,mul_zero]
      positivity
  rw [sampleAvg_smul,bernoulli_center_sq] at h
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  simpa [eventProb,mul_comm] using h

/-- An elementary fourth-moment lower bound on the absolute mean, avoiding
Cauchy--Schwarz, division, or approximate limiting distributions. -/
theorem abs_mean_lower_of_moments (P:Finset ℕ)(a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1)(f:Finset ℕ→ℝ)(u:ℝ)(hu:0<u)
    (h2:sampleAvg P a (fun S=>(f S)^2)=u^2)
    (h4:sampleAvg P a (fun S=>(f S)^4)≤4*u^4) :
    u/2≤sampleAvg P a (fun S=>|f S|) := by
  have hi :
      sampleAvg P a (fun S=>12*u^2*(f S)^2)≤
      sampleAvg P a (fun S=>16*u^3*|f S| + (f S)^4) := by
    apply sampleAvg_mono ha
    intro S _
    have hz : 0≤|f S| * (|f S| - 2*u)^2*(|f S| + 4*u) := by positivity
    have hsq : |f S| ^ 2=(f S)^2 := sq_abs _
    have h4eq : |f S| ^ 4=(f S)^4 := by
      calc
        |f S| ^ 4=(|f S| ^ 2)^2:=by ring
        _=((f S)^2)^2:=by rw [hsq]
        _=(f S)^4:=by ring
    have hex : |f S| * (|f S| - 2*u)^2*(|f S| + 4*u)=
        (f S)^4-12*u^2*(f S)^2+16*u^3*|f S| := by
      calc
        _=|f S| ^ 4-12*u^2*|f S| ^ 2+16*u^3*|f S|:=by ring
        _=_:=by rw [hsq,h4eq]
    rw [hex] at hz
    linarith
  rw [sampleAvg_smul,h2,sampleAvg_add,sampleAvg_smul] at hi
  let A:=sampleAvg P a (fun S=>|f S|)
  change 12*u^2*u^2≤16*u^3*A+sampleAvg P a (fun S=>(f S)^4) at hi
  have hg : 8*u^4≤16*u^3*A := by linarith
  have hh : (16*u^3)*(u/2)≤(16*u^3)*A := by
    calc
      _=8*u^4:=by ring
      _≤_:=hg
  exact le_of_mul_le_mul_left hh (by positivity)

/-- One-sided mass from mean zero and the second/fourth moments. -/
theorem pos_tail_of_moments (P:Finset ℕ)(a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1)(f:Finset ℕ→ℝ)(u:ℝ)(hu:0<u)
    (h0:sampleAvg P a f=0)
    (h2:sampleAvg P a (fun S=>(f S)^2)=u^2)
    (h4:sampleAvg P a (fun S=>(f S)^4)≤4*u^4) :
    1/64≤eventProb P a (fun S=>u/8≤f S) := by
  have hA:=abs_mean_lower_of_moments P a ha f u hu h2 h4
  have hi :
      sampleAvg P a (fun S=>8*u*(|f S| + f S))≤
      sampleAvg P a (fun S=>(2*u^2+(f S)^2)+64*u^2*eventIndicator (u/8≤f S)) := by
    apply sampleAvg_mono ha
    intro S _
    by_cases he:u/8≤f S
    · rw [eventIndicator_pos he,mul_one,abs_of_nonneg (by linarith : 0≤f S)]
      nlinarith [sq_nonneg (f S-8*u),sq_nonneg u]
    · rw [eventIndicator_neg he,mul_zero,add_zero]
      by_cases hz:0≤f S
      · rw [abs_of_nonneg hz]
        have hh:=mul_nonneg (show 0≤u by positivity) (show 0≤u/8-f S by linarith)
        nlinarith [sq_nonneg (f S)]
      · rw [abs_of_nonpos (le_of_not_ge hz)]
        ring_nf
        positivity
  rw [sampleAvg_smul,sampleAvg_add,h0,add_zero,
    sampleAvg_add,sampleAvg_add,sampleAvg_const,h2,sampleAvg_smul] at hi
  let p:=eventProb P a (fun S=>u/8≤f S)
  change 8*u*sampleAvg P a (fun S=>|f S|)≤2*u^2+u^2+64*u^2*p at hi
  have hh:=mul_le_mul_of_nonneg_left hA (show 0≤8*u by positivity)
  have hmul : (64*u^2)*(1/64:ℝ)≤(64*u^2)*p := by linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- Both actual Bernoulli tails carry at least 1/64 once the variance is ≥1. -/
theorem bernoulli_one_sided (P:Finset ℕ)(a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1)(u:ℝ)(hu:0<u)
    (huv:u^2=bernoulliVariance P a)(hvar:1≤bernoulliVariance P a) :
    1/64≤eventProb P a (fun S=>u/8≤bernoulliCenter P a S) ∧
    1/64≤eventProb P a (fun S=>bernoulliCenter P a S≤-(u/8)) := by
  have h0:=bernoulli_center_mean P a
  have h2:=bernoulli_center_sq P a
  have h4:=bernoulli_center_fourth_le_four P a ha hvar
  rw [←huv] at h2 h4
  have h4' : sampleAvg P a (fun S=>bernoulliCenter P a S^4)≤4*u^4 := by
    calc
      _≤4*(u^2)^2:=h4
      _=4*u^4:=by ring
  refine ⟨pos_tail_of_moments P a ha _ u hu h0 h2 h4',?_⟩
  have h0' : sampleAvg P a (fun S=>-bernoulliCenter P a S)=0 := by
    calc
      _=sampleAvg P a (fun S=>(-1:ℝ)*bernoulliCenter P a S):=by
        apply sampleAvg_congr
        intro S _
        ring
      _=0:=by rw [sampleAvg_smul,h0,mul_zero]
  have h2' : sampleAvg P a (fun S=>(-bernoulliCenter P a S)^2)=u^2 := by
    rw [show (fun S : Finset ℕ=>(-bernoulliCenter P a S)^2)=
      (fun S=>bernoulliCenter P a S^2) from funext (fun S=>by ring),h2]
  have h4'' : sampleAvg P a (fun S=>(-bernoulliCenter P a S)^4)≤4*u^4 := by
    rw [show (fun S : Finset ℕ=>(-bernoulliCenter P a S)^4)=
      (fun S=>bernoulliCenter P a S^4) from funext (fun S=>by ring)]
    exact h4'
  have hneg:=pos_tail_of_moments P a ha (fun S=>-bernoulliCenter P a S) u hu h0' h2' h4''
  apply hneg.trans
  apply eventProb_mono ha
  intro S _ h
  linarith

end ESS1967
