module
public import F19Proof.PhaseAveraging
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset Filter Set
open scoped BigOperators ENNReal Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

/-- A general finite-sum L1 localization inequality on pairwise disjoint
measurable sets. Every tail is subtracted twice, which accounts for both
the lost support and all cross cancellations. -/
theorem localized_norm_sum {α ι:Type*}[MeasurableSpace α][DecidableEq ι]
    (μ:Measure α)(s:Finset ι)(g:ι→α→ℝ)(B:ι→Set α)
    (hg:∀i∈s,Integrable (g i) μ)(hB:∀i∈s,MeasurableSet (B i))
    (hdis:∀i∈s,∀j∈s,i≠j→Disjoint (B i) (B j)):
    (∑ i∈s,((∫ r,‖g i r‖ ∂μ)-2*(∫ r in (B i)ᶜ,‖g i r‖ ∂μ)))≤
      ∫ r,‖∑ i∈s,g i r‖ ∂μ:=by
  classical
  let T (i:ι):α→ℝ:=(B i).indicator (g i)
  let E (i:ι):α→ℝ:=((B i)ᶜ).indicator (g i)
  let TN (i:ι):α→ℝ:=(B i).indicator (fun r=>‖g i r‖)
  let EN (i:ι):α→ℝ:=((B i)ᶜ).indicator (fun r=>‖g i r‖)
  have htn (i:ι)(r:α):‖T i r‖=TN i r:=by
    by_cases h:r∈B i <;> simp [T,TN,h]
  have hen (i:ι)(r:α):‖E i r‖=EN i r:=by
    by_cases h:r∈B i <;> simp [E,EN,h]
  have hsum (r:α):(∑ i∈s,T i r)+(∑ i∈s,E i r)=∑ i∈s,g i r:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:r∈B i <;> simp [T,E,h]
  have hnorm (r:α):‖∑ i∈s,T i r‖=∑ i∈s,TN i r:=by
    by_cases hex:∃i∈s,r∈B i
    · obtain ⟨i,hi,hr⟩:=hex
      have hother (j:ι)(hj:j∈s)(hji:j≠i):r∉B j:=by
        intro hjr
        exact Set.disjoint_left.mp (hdis j hj i hi hji) hjr hr
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji=>by simp [T,hother j hj hji]),
          Finset.sum_eq_single_of_mem i hi (fun j hj hji=>by simp [TN,hother j hj hji])]
      exact htn i r
    · have hzero (i:ι)(hi:i∈s):r∉B i:=fun hr=>hex ⟨i,hi,hr⟩
      rw [Finset.sum_eq_zero (fun i hi=>by simp [T,hzero i hi]),
          Finset.sum_eq_zero (fun i hi=>by simp [TN,hzero i hi]),norm_zero]
  have hpoint (r:α):(∑i∈s,TN i r)≤‖∑i∈s,g i r‖+∑i∈s,EN i r:=by
    rw [←hnorm]
    have h : (∑i∈s,T i r)=(∑i∈s,g i r)-(∑i∈s,E i r):=by linarith [hsum r]
    rw [h]
    calc
      _≤‖∑i∈s,g i r‖+‖∑i∈s,E i r‖:=norm_sub_le _ _
      _≤_:=by
        apply add_le_add_right
        rw [←show (∑i∈s,‖E i r‖)=∑i∈s,EN i r from Finset.sum_congr rfl (fun i hi=>hen i r)]
        exact norm_sum_le _ _
  have hti (i:ι)(hi:i∈s):Integrable (TN i) μ:=(hg i hi).norm.indicator (hB i hi)
  have hei (i:ι)(hi:i∈s):Integrable (EN i) μ:=(hg i hi).norm.indicator (hB i hi).compl
  have hgi:Integrable (fun r=>‖∑i∈s,g i r‖) μ:=(integrable_finsetSum s hg).norm
  have hle:=integral_mono (integrable_finsetSum s hti) (hgi.add (integrable_finsetSum s hei)) hpoint
  change (∫r,∑i∈s,TN i r ∂μ)≤∫r,‖∑i∈s,g i r‖+(∑i∈s,EN i r) ∂μ at hle
  rw [integral_finsetSum s hti,integral_add hgi (integrable_finsetSum s hei),
    integral_finsetSum s hei] at hle
  have ht (i:ι)(hi:i∈s):(∫r,TN i r ∂μ)=∫r in B i,‖g i r‖ ∂μ:=integral_indicator (hB i hi)
  have he (i:ι)(hi:i∈s):(∫r,EN i r ∂μ)=∫r in (B i)ᶜ,‖g i r‖ ∂μ:=integral_indicator (hB i hi).compl
  rw [Finset.sum_congr rfl ht,Finset.sum_congr rfl he] at hle
  have hmass : (∑ i∈s,∫r in B i,‖g i r‖ ∂μ)+(∑i∈s,∫r in (B i)ᶜ,‖g i r‖ ∂μ)=
      ∑i∈s,∫r,‖g i r‖ ∂μ:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi=>integral_add_compl (hB i hi) (hg i hi).norm)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith

def tailSet {m:ℕ}(i:Fin m)(L:ℝ):Set (Phase m):={r|L≤|(r i).1|}
theorem tailSet_measurable {m:ℕ}(i:Fin m)(L:ℝ):MeasurableSet (tailSet i L):=by
  unfold tailSet
  exact measurableSet_le measurable_const
    ((continuous_fst.comp (continuous_apply i)).abs.measurable)

theorem tail_small {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(i:Fin m)(ε:ℝ)(hε:0<ε):
    ∃ L:ℝ,0<L ∧ ∀l≥L,(∫ r in tailSet i l,‖H r‖)≤ε:=by
  have hanti:Antitone (tailSet i):=by
    intro a b hab r hr
    exact hab.trans hr
  have hinter:(⋂ l:ℝ,tailSet i l)=∅:=by
    ext r
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro hh
    have he:=hh (|(r i).1|+1)
    change |(r i).1|+1≤|(r i).1| at he
    linarith
  have ht := tendsto_setIntegral_of_antitone (tailSet_measurable i) hanti
    (show ∃l:ℝ,IntegrableOn (fun r:Phase m=>‖H r‖) (tailSet i l) from ⟨0,hH.norm.integrableOn⟩)
  rw [hinter,setIntegral_empty] at ht
  have h := ht.eventually (Iio_mem_nhds hε)
  obtain ⟨L,hL⟩:=eventually_atTop.1 h
  refine ⟨max L 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro l hl
  exact (hL l ((le_max_left L 1).trans hl)).le

end
end F19
