module
public import GapRowLaw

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

def ratioKernel (q:ℝ) (r k:ℕ) : Measure ℝ := rowBorn (pairLaw (q^k/q^r) 1)

theorem weight_ratio (s:Finset ℕ) (q:ℝ) (hq:0 < q) (hs:s.Nonempty)
    (r e f:ℕ) (hf:f≤r) :
    spectrumWeight s q e/spectrumWeight s q f=q^(e+(r-f))/q^r := by
  have h0 : powerTotal s q≠0 := (powerTotal_pos s q hq hs).ne'
  have hf0 := pow_ne_zero f hq.ne'
  have hr0 := pow_ne_zero r hq.ne'
  unfold spectrumWeight
  rw [pow_add]
  field_simp [h0,hf0,hr0]
  rw [←pow_add,Nat.add_sub_of_le hf]

theorem ratio_grouping (s:Finset ℕ) (r:ℕ) (hs:∀e∈s,e≤r)
    (a:ℕ→ℕ→ℝ) (K:ℕ→ℝ) :
    (∑ e∈s, ∑ f∈s,a e f*K (e+(r-f))) =
      ∑ k∈Finset.range (2*r+1),(∑ e∈s,∑ f∈s,if e+(r-f)=k then a e f else 0)*K k := by
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  have hk : e+(r-f)∈Finset.range (2*r+1) := by
    rw [Finset.mem_range]
    have := hs e he
    omega
  symm
  rw [Finset.sum_eq_single (e+(r-f))]
  · simp
  · intro k hk' hne
    simp [Ne.symm hne]
  · intro hh
    exact (hh hk).elim

theorem gapBorn_grouped (s:Finset ℕ) (r:ℕ) (q:ℝ) (hq:1 < q) (hs:s.Nonempty)
    (hb:∀e∈s,e≤r) (A:Set ℝ) (hA:MeasurableSet A) :
    (rowBorn (gapRowLaw s q) A).toReal =
      ∑ k∈Finset.range (2*r+1),diffCoeff s r k q*(ratioKernel q r k A).toReal := by
  rw [gapBorn_signed s q hq hs A hA]
  simp only [Fintype.sum_prod_type,gapCoeffs,gapPairs]
  have he (e f:↥s) :
      (rowBorn (pairLaw (spectrumWeight s q e.val) (spectrumWeight s q f.val)) A).toReal =
      spectrumWeight s q f.val*(ratioKernel q r (e.val+(r-f.val)) A).toReal := by
    rw [pairBorn_scale_real _ _ (spectrumWeight_pos s q (by linarith) hs f.val) A]
    rw [weight_ratio s q (by linarith) hs r e.val f.val (hb _ f.property)]
    rfl
  simp_rw [he]
  have hF (e:ℕ) : (∑ f:↥s,geomResidue s q e*geomResidue s q f.val*
      (spectrumWeight s q f.val*(ratioKernel q r (e+(r-f.val)) A).toReal)) =
      ∑ f∈s,geomResidue s q e*geomResidue s q f*
      (spectrumWeight s q f*(ratioKernel q r (e+(r-f)) A).toReal) :=
    Finset.sum_attach s (fun f:ℕ=>geomResidue s q e*geomResidue s q f*(spectrumWeight s q f*(ratioKernel q r (e+(r-f)) A).toReal))
  simp_rw [hF]
  rw [show (∑ e:↥s,∑ f∈s,geomResidue s q e.val*geomResidue s q f*
      (spectrumWeight s q f*(ratioKernel q r (e.val+(r-f)) A).toReal)) =
      ∑ e∈s,∑ f∈s,geomResidue s q e*geomResidue s q f*
      (spectrumWeight s q f*(ratioKernel q r (e+(r-f)) A).toReal) from Finset.sum_attach s (fun e:ℕ=>∑ f∈s,geomResidue s q e*geomResidue s q f*(spectrumWeight s q f*(ratioKernel q r (e+(r-f)) A).toReal))]
  unfold diffCoeff
  rw [← ratio_grouping s r hb (fun e f=>geomResidue s q e*geomResidue s q f*q^f/powerTotal s q)
    (fun k=>(ratioKernel q r k A).toReal)]
  apply Finset.sum_congr rfl
  intro e he'
  apply Finset.sum_congr rfl
  intro f hf'
  unfold spectrumWeight
  ring

theorem gapBorn_prop (L:ℕ) (hL:0 < L) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^L)^5=1+q^L+(q^L)^2) (A:Set ℝ) (hA:MeasurableSet A) :
    (rowBorn (gapRowLaw (gapSet (4*L) (2*L)) q) A).toReal =
      flipConst L q*(rowBorn (gapRowLaw (gapSet (4*L) (3*L)) q) A).toReal := by
  rw [gapBorn_grouped _ (4*L) q hq (gap_nonempty _ _ (by omega) (by omega)) (gap_bound _ _) A hA,
    gapBorn_grouped _ (4*L) q hq (gap_nonempty _ _ (by omega) (by omega)) (gap_bound _ _) A hA]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [diff_coeff_flip L hL q hq hroot k]
  ring

theorem gapBorn_flip (L:ℕ) (hL:0 < L) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^L)^5=1+q^L+(q^L)^2) :
    rowBorn (gapRowLaw (gapSet (4*L) (2*L)) q)=
      rowBorn (gapRowLaw (gapSet (4*L) (3*L)) q) := by
  have hq0:0 < q := by linarith
  have hs2 : (gapSet (4*L) (2*L)).Nonempty:=gap_nonempty _ _ (by omega) (by omega)
  have hs3 : (gapSet (4*L) (3*L)).Nonempty:=gap_nonempty _ _ (by omega) (by omega)
  have hc := gapBorn_prop L hL q hq hroot Set.univ MeasurableSet.univ
  rw [gapBorn_mass _ _ hq0 hs2,gapBorn_mass _ _ hq0 hs3,ENNReal.toReal_one,mul_one] at hc
  have : IsFiniteMeasure (rowBorn (gapRowLaw (gapSet (4*L) (2*L)) q)) :=
    gapBorn_finite _ _ hq0 hs2
  have : IsFiniteMeasure (rowBorn (gapRowLaw (gapSet (4*L) (3*L)) q)) :=
    gapBorn_finite _ _ hq0 hs3
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [gapBorn_prop L hL q hq hroot A hA,←hc,one_mul]

#print axioms gapBorn_grouped
#print axioms gapBorn_flip
end
end C19
