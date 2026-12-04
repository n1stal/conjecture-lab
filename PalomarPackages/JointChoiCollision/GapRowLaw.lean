module
public import PairKernel
public import GeometricFlip

@[expose] public section
namespace C19
noncomputable section
open Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000

def spectrumWeight (s:Finset ℕ) (q:ℝ) (e:ℕ):ℝ:=q^e/powerTotal s q

def gapRowLaw (s:Finset ℕ) (q:ℝ) : Measure PairSpace :=
  rowLaw (fun (_:Qubit) (e:↥s)=>spectrumWeight s q e.val)

instance gapRowLaw_prob (s:Finset ℕ) (q:ℝ) : IsProbabilityMeasure (gapRowLaw s q) := by
  unfold gapRowLaw
  infer_instance

theorem spectrumWeight_pos (s:Finset ℕ) (q:ℝ) (hq:0 < q) (hs:s.Nonempty) (e:ℕ) :
    0 < spectrumWeight s q e := div_pos (pow_pos hq _) (powerTotal_pos s q hq hs)

theorem spectrumWeight_sum (s:Finset ℕ) (q:ℝ) (hq:0 < q) (hs:s.Nonempty) :
    (∑ e:↥s,spectrumWeight s q e.val)=1 := by
  rw [show (∑ e:↥s,spectrumWeight s q e.val)=∑ e∈s,spectrumWeight s q e from Finset.sum_attach _ _]
  unfold spectrumWeight
  simp only [div_eq_mul_inv]
  rw [←Finset.sum_mul,←powerTotal,mul_inv_cancel₀ (powerTotal_pos s q hq hs).ne']

theorem gapBorn_mass (s:Finset ℕ) (q:ℝ) (hq:0 < q) (hs:s.Nonempty) :
    rowBorn (gapRowLaw s q) Set.univ=1 := by
  rw [gapRowLaw,rowBorn_mass (I:=↥s)
    (fun (_:Qubit) (e:↥s)=>spectrumWeight s q e.val) (fun _ e=>(spectrumWeight_pos s q hq hs e.val).le)]
  change ENNReal.ofReal (((∑ e:↥s,spectrumWeight s q e.val)+(∑ e:↥s,spectrumWeight s q e.val))/2)=1
  rw [spectrumWeight_sum s q hq hs]
  norm_num

theorem gapBorn_finite (s:Finset ℕ) (q:ℝ) (hq:0 < q) (hs:s.Nonempty) :
    IsFiniteMeasure (rowBorn (gapRowLaw s q)) := ⟨by rw [gapBorn_mass s q hq hs]; exact ENNReal.one_lt_top⟩

theorem geomResidue_cast (s:Finset ℕ) (q:ℝ) (e:ℕ) :
    (geomResidue s q e:ℂ)=residue s (fun j:ℕ=>(q:ℂ)^j) e := by
  simp only [geomResidue,residue,Complex.ofReal_div,Complex.ofReal_prod,Complex.ofReal_pow,
    Complex.ofReal_sub]

theorem spectrumWeight_inj (s:Finset ℕ) (q:ℝ) (hq:1 < q) (hs:s.Nonempty) :
    Function.Injective (fun e:ℕ=>(spectrumWeight s q e:ℂ)) := by
  intro e f h
  change (spectrumWeight s q e:ℂ) = (spectrumWeight s q f:ℂ) at h
  have h' : spectrumWeight s q e = spectrumWeight s q f := by exact_mod_cast h
  unfold spectrumWeight at h'
  have h0 := (powerTotal_pos s q (by linarith) hs).ne'
  exact (pow_right_strictMono₀ hq).injective ((div_left_inj₀ h0).mp h')

theorem spectrumWeight_char_one (s:Finset ℕ) (q:ℝ) (hq:1 < q) (hs:s.Nonempty) (t:ℝ) :
    (∏ e:↥s,(1-((spectrumWeight s q e.val*t:ℝ):ℂ)*Complex.I)⁻¹)=
      ∑ e:↥s,(geomResidue s q e.val:ℂ)*(1-((spectrumWeight s q e.val*t:ℝ):ℂ)*Complex.I)⁻¹ := by
  let v : ℕ→ℂ := fun e=>(spectrumWeight s q e:ℂ)
  let z : ℂ := -(t:ℂ)*Complex.I
  have hv : Set.InjOn v s := (spectrumWeight_inj s q hq hs).injOn
  have hn (e:ℕ) (he:e∈s):v e≠0 := by
    change (spectrumWeight s q e:ℂ) ≠0
    exact_mod_cast (spectrumWeight_pos s q (by linarith) hs e).ne'
  have he (e:ℕ) : 1+v e*z=1-((spectrumWeight s q e*t:ℝ):ℂ)*Complex.I := by
    unfold v z
    push_cast
    ring
  have hz (e:ℕ) (he':e∈s):1+v e*z≠0 := by
    rw [he]
    intro hh
    have hr:=congrArg Complex.re hh
    norm_num [Complex.mul_re,Complex.mul_im] at hr
  have hr := residue_partial_fractions s v hs hv hn z hz
  have hc (e:ℕ) (he:e∈s) : residue s v e=(geomResidue s q e:ℂ) := by
    rw [geomResidue_cast]
    have hi : Set.InjOn (fun j:ℕ=>(q:ℂ)^j) s := by
      intro a ha b hb hh
      change (q:ℂ)^a=(q:ℂ)^b at hh
      have hh' : q^a=q^b := by exact_mod_cast hh
      exact (pow_right_strictMono₀ hq).injective hh'
    have h0 : (powerTotal s q:ℂ) ≠ 0 := by exact_mod_cast (powerTotal_pos s q (by linarith) hs).ne'
    have hd : v = fun e:ℕ=>(q:ℂ)^e/(powerTotal s q:ℂ) := by
      funext e
      simp [v,spectrumWeight,Complex.ofReal_div,Complex.ofReal_pow]
    rw [hd]
    exact residue_scale s _ e he _ h0 hi
  simp_rw [he] at hr
  rw [show (∏ e:↥s,(1-((spectrumWeight s q e.val*t:ℝ):ℂ)*Complex.I)⁻¹)=
      ∏ e∈s,(1-((spectrumWeight s q e*t:ℝ):ℂ)*Complex.I)⁻¹ from Finset.prod_attach s (fun e:ℕ=>(1-((spectrumWeight s q e*t:ℝ):ℂ)*Complex.I)⁻¹),
    Finset.prod_inv_distrib,hr]
  rw [show (∑ e:↥s,(geomResidue s q e.val:ℂ)*(1-((spectrumWeight s q e.val*t:ℝ):ℂ)*Complex.I)⁻¹)=
    ∑ e∈s,(geomResidue s q e:ℂ)*(1-((spectrumWeight s q e*t:ℝ):ℂ)*Complex.I)⁻¹
    from Finset.sum_attach s (fun e:ℕ=>(geomResidue s q e:ℂ)*(1-((spectrumWeight s q e*t:ℝ):ℂ)*Complex.I)⁻¹)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i hi,div_eq_mul_inv]

def gapCoeffs (s:Finset ℕ) (q:ℝ) (ef:↥s×↥s):ℝ:=
  geomResidue s q ef.1.val*geomResidue s q ef.2.val

def gapPairs (s:Finset ℕ) (q:ℝ) (ef:↥s×↥s):Measure PairSpace:=
  pairLaw (spectrumWeight s q ef.1.val) (spectrumWeight s q ef.2.val)

theorem gapRow_char (s:Finset ℕ) (q:ℝ) (hq:1 < q) (hs:s.Nonempty) (t:PairSpace) :
    charFun (gapRowLaw s q) t=∑ ef:↥s×↥s,(gapCoeffs s q ef:ℂ)*charFun (gapPairs s q ef) t := by
  rw [gapRowLaw,rowLaw_char,Fin.prod_univ_two]
  rw [spectrumWeight_char_one s q hq hs,spectrumWeight_char_one s q hq hs]
  simp only [Fintype.sum_prod_type,gapCoeffs,gapPairs,pairLaw_char,Complex.ofReal_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem gapBorn_signed (s:Finset ℕ) (q:ℝ) (hq:1 < q) (hs:s.Nonempty)
    (A:Set ℝ) (hA:MeasurableSet A) :
    (rowBorn (gapRowLaw s q) A).toReal =
      ∑ ef:↥s×↥s,gapCoeffs s q ef*(rowBorn (gapPairs s q ef) A).toReal := by
  have hq0:0 < q:=by linarith
  have : IsFiniteMeasure (rowBorn (gapRowLaw s q)) := gapBorn_finite s q hq0 hs
  have : ∀ef:↥s×↥s,IsFiniteMeasure (gapPairs s q ef) := fun ef => by unfold gapPairs; infer_instance
  have : ∀ef:↥s×↥s,IsFiniteMeasure (rowBorn (gapPairs s q ef)) := fun ef =>
    pairBorn_finite _ _ (spectrumWeight_pos s q hq0 hs ef.1.val).le
      (spectrumWeight_pos s q hq0 hs ef.2.val).le
  exact signed_born_formula (gapCoeffs s q) (gapRowLaw s q) (gapPairs s q)
    (gapRow_char s q hq hs) A hA

#print axioms spectrumWeight_char_one
#print axioms gapBorn_signed
end
end C19
