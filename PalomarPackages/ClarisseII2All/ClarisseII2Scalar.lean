module
public import ClarisseSharpness

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

/-- Exact algebraic optimizer of the conjectured diagonal filtered
reduction-witness family for the unequal four-level pure state. -/
def filterWeights:Fin 4→ℝ:=fun i=>if i.val<2 then optimalT else 1

theorem t_quadratic:44*optimalT^2+15*optimalT-26=0:=by
  have h:=Real.sq_sqrt (show (0:ℝ)≤4801 by norm_num)
  unfold optimalT
  field_simp
  nlinarith only [h]

theorem t_range:3/5<optimalT ∧ optimalT<5/8:=by
  have hq:=t_quadratic
  have hpos:0≤optimalT:=by
    unfold optimalT
    have hs:=Real.sqrt_nonneg (4801:ℝ)
    have hq:=Real.sq_sqrt (show (0:ℝ)≤4801 by norm_num)
    have hr:15≤Real.sqrt 4801:=by
      by_contra h
      have e:=mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (add_nonneg (show (0:ℝ)≤15 by norm_num) hs)
      nlinarith only [e,hq]
    linarith
  constructor
  · by_contra! h
    have e:=mul_nonneg (sub_nonneg.mpr h) (add_nonneg hpos (show (0:ℝ)≤3/5 by norm_num))
    nlinarith only [hq,e,h]
  · by_contra! h
    have e:=mul_nonneg (sub_nonneg.mpr h) (add_nonneg hpos (show (0:ℝ)≤5/8 by norm_num))
    nlinarith only [hq,e,h]

theorem lambda_range:0<optimalL ∧ optimalL<1/40:=by
  have h:=t_range
  have den:0<5*(6+5*optimalT):=by linarith [h.1]
  unfold optimalL
  constructor
  · exact div_pos (by linarith [h.2]) den
  · apply (div_lt_iff₀ den).2
    linarith [h.1]

theorem lambda_cross:(24+20*optimalT)*optimalL=(8/5)*(1-optimalT):=by
  have hn:6+optimalT*5≠0:=by have h:=t_range.1;linarith
  unfold optimalL
  field_simp [hn]
  ring

theorem lambda_const:10*optimalL+1/5=optimalT^2*(10*optimalL+4/5):=by
  have hn:6+optimalT*5≠0:=by have h:=t_range.1;linarith
  have ht:=t_quadratic
  unfold optimalL
  field_simp [hn]
  nlinarith only [ht]

theorem amplitude_sq(i:Fin 4):(amplitudes i)^2=if i.val<2 then 2/5 else 1/10:=by
  unfold amplitudes
  have h:=Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  split_ifs <;> rw [div_pow,h] <;> norm_num

theorem amp_mass:mass (diagVec amplitudes)=1:=by
  unfold mass
  rw [Fintype.sum_prod_type]
  have hh (i:Fin 4):∑j:Fin 4,normSq (diagVec amplitudes (i,j))=(amplitudes i)^2:=by
    rw [sum_eq_single i]
    · rw [diagVec_diag]
      simp [Complex.normSq_apply,pow_two]
    · intro j _ hj
      rw [diagVec_offdiag _ _ hj.symm,normSq_zero]
    · simp
  simp_rw [hh,amplitude_sq]
  norm_num [Fin.sum_univ_four]

theorem filterWeights_pos(i:Fin 4):0<filterWeights i:=by
  unfold filterWeights
  split_ifs
  · linarith [t_range.1]
  · norm_num

theorem expanded_num(a:Fin 4→ℝ):
    filtNumerator a=((2*(a 0+a 1)+a 2+a 3)^2-3*(4*(a 0)^2+4*(a 1)^2+(a 2)^2+(a 3)^2))/10:=by
  have hs:Real.sqrt (10:ℝ)≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq:=Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  unfold filtNumerator
  have he:(∑i:Fin 4,a i*amplitudes i)=(2*(a 0+a 1)+a 2+a 3)/Real.sqrt 10:=by
    norm_num [Fin.sum_univ_four,amplitudes]
    field_simp [hs]
  rw [he,div_pow,hsq]
  simp_rw [amplitude_sq]
  norm_num [Fin.sum_univ_four]
  ring

theorem square_fact(a:Fin 4→ℝ):
    optimalL*filtDenominator a-filtNumerator a =
      (10*optimalL+4/5)*(((a 0+a 1)/2)-optimalT*((a 2+a 3)/2))^2
      +(6/5-optimalL)*((a 0-a 1)^2/2)
      +(3/10-optimalL)*((a 2-a 3)^2/2):=by
  rw [expanded_num]
  unfold filtDenominator
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  have hc:=lambda_cross
  have hk:=lambda_const
  -- Expand only the two scalar coefficient identities, leaving filter
  -- values arbitrary; no positivity or optimization assumption is used.
  linear_combination ((a 0+a 1)*(a 2+a 3)/4)*hc +
     ((a 2+a 3)^2/4)*hk

theorem global_bound(a:Fin 4→ℝ):
    filtNumerator a≤optimalL*filtDenominator a:=by
  have hl:=lambda_range
  have h:=square_fact a
  have h1:0≤(10*optimalL+4/5)*(((a 0+a 1)/2)-optimalT*((a 2+a 3)/2))^2:=
    mul_nonneg (by linarith [hl.1]) (sq_nonneg _)
  have h2:0≤(6/5-optimalL)*((a 0-a 1)^2/2):=
    mul_nonneg (by linarith [hl.2]) (by positivity)
  have h3:0≤(3/10-optimalL)*((a 2-a 3)^2/2):=
    mul_nonneg (by linarith [hl.2]) (by positivity)
  linarith

theorem optimal_eq:filtNumerator filterWeights=optimalL*filtDenominator filterWeights:=by
  have h:=square_fact filterWeights
  norm_num [filterWeights] at h
  ring_nf at h ⊢
  linarith

theorem impossible_moment:
    ¬(2*optimalT-1)^2/(10:ℝ)=optimalL*(optimalT-1)^2:=by
  have h:=t_range
  have hl:=lambda_range
  intro e
  have g:0<2*optimalT-1-(1-optimalT)/2:=by linarith [h.1]
  have g2:0<2*optimalT-1+(1-optimalT)/2:=by linarith [h.1]
  have ge:=mul_pos g g2
  have zz:0<(optimalT-1)^2:=sq_pos_of_ne_zero (by linarith [h.2])
  have hh:=mul_pos (sub_pos.mpr hl.2) zz
  nlinarith only [e,ge,hh]

#print axioms global_bound
#print axioms optimal_eq
#print axioms impossible_moment
end
end ClarisseII2
