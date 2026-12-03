module
public import CrossPhysical
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m N:ℕ}{w:Weights m}

theorem typeMass_le_trace (t:CT m N){X:Op (WordPair m N)}(hX:X.PosSemidef):
    typeMass t X≤trR X:=by
  rw[typeMass_diag]
  unfold trR Matrix.trace Matrix.diag
  rw[Complex.re_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _=>
    (Complex.nonneg_iff.mp (hX.diag_nonneg (i:=p))).1)

theorem typeCompress_budget (t:CT m N){X:Op (WordPair m N)}{L:ℝ}(hX:budget X L):
    budget (typeCompress t X) L:=by
  obtain ⟨P,Q,hP,hQ,he,hL⟩:=hX
  refine ⟨typeCompress t P,typeCompress t Q,typeCompress_psd _ hP,typeCompress_psd _ hQ,?_,?_⟩
  · rw[he,typeCompress_sub]
  · exact (add_le_add (typeMass_le_trace t hP) (typeMass_le_trace t hQ)).trans hL

/-- Literal PSD pinching order on the two local count vectors.
Proof is the direct sum of positive differences of projections. -/
theorem typePinch_order{X:Op (WordPair m N)}(hX:X.PosSemidef):
    (((Fintype.card (CT m N):ℂ) • ∑t:CT m N,typeCompress t X)-X).PosSemidef:=by
  let E:=typeProj (m:=m) (N:=N)
  have hE (t:CT m N):(E t)ᴴ=E t:=typeProj_herm t
  have hsum:∑t:CT m N,E t=1:=typeProj_sum
  have hcross:∑s:CT m N,∑t:CT m N,E s*X*E t=X:=by
    simp_rw[←Matrix.mul_sum,hsum,Matrix.mul_one]
    rw[←Matrix.sum_mul,hsum,Matrix.one_mul]
  have h:(∑s:CT m N,∑t:CT m N,(E s-E t)ᴴ*X*(E s-E t)).PosSemidef:=by
    exact Matrix.posSemidef_sum _ (fun s _=>Matrix.posSemidef_sum _ (fun t _=>
      hX.conjTranspose_mul_mul_same _))
  have h':((1/2:ℂ) • ∑s:CT m N,∑t:CT m N,(E s-E t)ᴴ*X*(E s-E t)).PosSemidef:=
    h.smul (by norm_num[Complex.nonneg_iff])
  convert h' using 1
  simp only[Matrix.conjTranspose_sub,hE,Matrix.sub_mul,Matrix.mul_sub]
  ext p q
  simp only[Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.sum_apply]
  have he:(∑s:CT m N,∑t:CT m N,(E t*X*E s) p q)=
      ∑s:CT m N,∑t:CT m N,(E s*X*E t) p q:=Finset.sum_comm
  have hf:(∑s:CT m N,∑t:CT m N,(E s*X*E t) p q)=X p q:=by
    have hh:=congrArg (fun M:Op (WordPair m N)=>M p q) hcross
    simpa only[Matrix.sum_apply] using hh
  simp only[Finset.sum_sub_distrib]
  rw[he,hf]
  simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
  change (Fintype.card (CT m N):ℂ)*(∑s:CT m N,(E s*X*E s) p q)-X p q=_
  ring

namespace Root
variable (c:Root w)

def typeScore (t:CT m N):ℝ:=countExp c.logB t.1+countExp c.logA t.2

theorem sqrtA_scale (i:Fin m):
    Real.sqrt (c.A i)=Real.sqrt (w.alpha i)*Real.exp (-c.logA i/2):=by
  by_cases h:w.alpha i=0
  · have hA:c.A i=0:=by unfold A;rw[h,c.s_zero_alpha i h,sub_zero]
    simp[h,hA]
  · have ha:0<w.alpha i:=lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm h)
    have hA:=c.A_pos i ha
    unfold logA
    rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hA,
      Real.rpow_def_of_pos ha,←Real.exp_add,Real.log_div ha.ne' hA.ne']
    congr 1;ring
theorem sqrtB_scale (i:Fin m):
    Real.sqrt (c.B i)=Real.sqrt (w.beta i)*Real.exp (-c.logB i/2):=by
  by_cases h:w.beta i=0
  · have hB:c.B i=0:=by unfold B;rw[h,c.s_zero_beta i h,sub_zero]
    simp[h,hB]
  · have hb:0<w.beta i:=lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm h)
    have hB:=c.B_pos i hb
    unfold logB
    rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hB,
      Real.rpow_def_of_pos hb,←Real.exp_add,Real.log_div hb.ne' hB.ne']
    congr 1;ring

theorem pairWeight_exp_half (g f:Coeff m) (t:CT m N):
    pairWeight (fun i=>Real.exp (g i/2)) (fun i=>Real.exp (f i/2)) t
      =Real.exp (pairExp g f t/2):=by
  unfold pairWeight pairExp
  rw[countExp_exp,countExp_exp,←Real.exp_add]
  congr 1;ring
theorem amplitudeWeight_tilt (f:LabelTuple m N)(o:Orient N):
    amplitudeWeight c.A 1 c.B f o=
      Real.exp (-c.typeScore (wordType (crossWord f o))/2)*
        amplitudeWeight w.alpha 1 w.beta f o:=by
  have hp:pairWeight (fun i=>Real.exp (-c.logB i/2))
      (fun i=>Real.exp (-c.logA i/2)) (wordType (crossWord f o))
      =Real.exp (-c.typeScore (wordType (crossWord f o))/2):=by
    rw[pairWeight_exp_half]
    unfold pairExp typeScore
    rw[countExp_neg,countExp_neg]
    congr 1;ring
  rw[←hp,amplitudeWeight_count,amplitudeWeight_count]
  unfold pairWeight countWeight
  simp only[one_mul,crossWord_countA,crossWord_countB]
  simp_rw[c.sqrtA_scale,c.sqrtB_scale,mul_pow]
  simp_rw[Finset.prod_mul_distrib]
  ring

/-- Actual type-compressed tensor density scaling, including zero
orientation probabilities with the usual zero-log convention. -/
theorem type_tilt_exact (t:CT m N):
    typeCompress t (wordTensor c.tiltedState N)=
      ((Real.exp (-c.typeScore t):ℝ):ℂ) • typeCompress t (wordTensor w.state N):=by
  ext p r
  simp only[Matrix.smul_apply,smul_eq_mul,typeProject_apply]
  by_cases ht:wordType p=t∧wordType r=t
  · simp only[ht.1,ht.2,and_self,ite_true]
    unfold tiltedState Weights.state rawState
    by_cases hp:isCross p
    · obtain ⟨f,o,rfl⟩:=hp
      by_cases hr:isCross r
      · obtain ⟨g,v,rfl⟩:=hr
        simp only[pairTensor_cross]
        by_cases hg:f=g
        · subst g
          simp only[ite_true,c.amplitudeWeight_tilt,ht.1,ht.2]
          have he:Real.exp (-c.typeScore t/2)*Real.exp (-c.typeScore t/2)=Real.exp (-c.typeScore t):=by
            rw[←Real.exp_add]
            congr 1
            ring
          rw[←he]
          push_cast
          ring
        · simp[hg]
      · have ha:wordTensor (pairState c.A 1 c.B) N (crossWord f o) r=0:=
          wordTensor_nonCross_right (show (pairState c.A 1 c.B).PosSemidef from rawState_psd c.A c.B)
            (pairState_nonCross _ _ _) _ _ hr
        have hb:wordTensor (pairState w.alpha 1 w.beta) N (crossWord f o) r=0:=
          wordTensor_nonCross_right (show (pairState w.alpha 1 w.beta).PosSemidef from rawState_psd w.alpha w.beta)
            (pairState_nonCross _ _ _) _ _ hr
        rw[ha,hb,mul_zero]
    · rw[wordTensor_nonCross (pairState_nonCross _ _ _) _ _ hp,
        wordTensor_nonCross (pairState_nonCross _ _ _) _ _ hp,mul_zero]
  · simp[ht]

theorem type_budget (t:CT m N):
    budget (pt (typeCompress t (wordTensor w.state N))) (Real.exp (c.typeScore t)):=by
  have h:=typeCompress_budget t (wordTensor_budget_one c.tilt_budget N)
  rw[←wordTensor_pt,←typeCompress_pt,c.type_tilt_exact,pt_smul] at h
  have h' := budget_scale_inv (Real.exp_pos _) h
  simpa[Real.exp_neg] using h'

theorem typeScore_typical (ha:0<w.a){δ:ℝ}{t:CT m N}
    (ht:iidNear w.q w.a w.beta δ t):
    c.typeScore t≤(N:ℝ)*(c.rate+δ*(∑i:Fin m,(c.logA i+c.logB i))):=by
  have hA (i:Fin m):((t.2 i).val:ℝ)≤(N:ℝ)*w.alpha i+δ*(N:ℝ):=by
    have h:= (abs_le.mp (ht (i,false))).2
    change ((t.2 i).val:ℝ)-(N:ℝ)*(w.a*w.q i)≤δ*(N:ℝ) at h
    rw[w.aq ha i] at h
    linarith
  have hB (i:Fin m):((t.1 i).val:ℝ)≤(N:ℝ)*w.beta i+δ*(N:ℝ):=by
    have h:= (abs_le.mp (ht (i,true))).2
    change ((t.1 i).val:ℝ)-(N:ℝ)*w.beta i≤δ*(N:ℝ) at h
    linarith
  unfold typeScore countExp rate localRate
  calc
    _≤(∑i:Fin m,((N:ℝ)*w.beta i+δ*(N:ℝ))*c.logB i)+
          ∑i:Fin m,((N:ℝ)*w.alpha i+δ*(N:ℝ))*c.logA i :=
      add_le_add (sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hB i) (c.logB_nonneg i))
        (sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hA i) (c.logA_nonneg i))
    _=_:=by
      simp_rw[add_mul]
      simp only[sum_add_distrib]
      simp_rw[mul_assoc,←Finset.mul_sum]
      ring

end Root
#print axioms typePinch_order
#print axioms Root.type_tilt_exact
#print axioms Root.type_budget
#print axioms Root.typeScore_typical
end
end Cross
end General
end PlatypusPPT
