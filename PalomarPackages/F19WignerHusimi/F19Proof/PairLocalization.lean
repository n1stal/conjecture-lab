module
public import F19Proof.PairTerms
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset Set
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def centerNat (p:PIndex):ℕ:=(3:ℕ)^p.1.val+3^p.2.val

theorem centerNat_inj (p q:PIndex)(hp:p∈upperPairs)(hq:q∈upperPairs)
    (he:centerNat p=centerNat q):p=q:=by
  have hp' : p.1≤p.2:=(Finset.mem_filter.mp hp).2
  have hq' : q.1≤q.2:=(Finset.mem_filter.mp hq).2
  have h:=unordered_sum_unique p.1.val p.2.val q.1.val q.2.val hp' hq' he
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem nat_cast_gap (a b:ℕ)(h:a≠b):1≤|(a:ℝ)-(b:ℝ)|:=by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hh:a+1≤b:=by omega
    have hh' : (a:ℝ)+1≤b:=by exact_mod_cast hh
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh:b+1≤a:=by omega
    have hh' : (b:ℝ)+1≤a:=by exact_mod_cast hh
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem midpoint_cast (R:ℝ)(p:PIndex):midpoint R p=R*(centerNat p:ℝ)/2:=by
  unfold midpoint centerNat
  push_cast
  rfl

theorem midpoint_gap (R:ℝ)(hR:0<R)(p q:PIndex)(hp:p∈upperPairs)(hq:q∈upperPairs)
    (hne:p≠q):R/2≤|midpoint R p-midpoint R q|:=by
  have hn:centerNat p≠centerNat q:=fun he=>hne (centerNat_inj p q hp hq he)
  have hg:=nat_cast_gap _ _ hn
  rw [midpoint_cast,midpoint_cast,
    show R*(centerNat p:ℝ)/2-R*(centerNat q:ℝ)/2=
      R/2*((centerNat p:ℝ)-(centerNat q:ℝ)) by ring,abs_mul,
    abs_of_pos (div_pos hR (by norm_num))]
  simpa using mul_le_mul_of_nonneg_left hg (div_pos hR (by norm_num)).le

theorem frequency_gap (R:ℝ)(hR:0<R)(p:PIndex)(hp:p.1≠p.2):
    R≤|frequency R p|:=by
  have hn:p.1.val≠p.2.val:=fun h=>hp (Fin.ext h)
  have hpow:(3:ℕ)^p.1.val≠3^p.2.val:=
    fun h=>hn ((pow_right_strictMono₀ (by norm_num:(1:ℕ)<3)).injective h)
  have hg:=nat_cast_gap _ _ hpow
  push_cast at hg
  unfold frequency
  rw [abs_mul,abs_of_pos hR]
  simpa using mul_le_mul_of_nonneg_left hg hR.le

def slab (n:ℕ)(R L:ℝ)(p:PIndex):Set (Phase (n+3)):=
  {r| |(r (0:Fin (n+3))).1-midpoint R p| < L}

theorem slab_measurable (n:ℕ)(R L:ℝ)(p:PIndex):MeasurableSet (slab n R L p):=by
  unfold slab
  exact measurableSet_lt
    (((continuous_fst.comp (continuous_apply (0:Fin (n+3)))).sub continuous_const).abs.measurable)
    measurable_const

theorem slab_disjoint (n:ℕ)(R L:ℝ)(hR:0<R)(hLR:4*L≤R)
    (p q:PIndex)(hp:p∈upperPairs)(hq:q∈upperPairs)(hne:p≠q):
    Disjoint (slab n R L p) (slab n R L q):=by
  apply Set.disjoint_left.mpr
  intro r hrp hrq
  change |(r (0:Fin (n+3))).1-midpoint R p| < L at hrp
  change |(r (0:Fin (n+3))).1-midpoint R q| < L at hrq
  have h:=midpoint_gap R hR p q hp hq hne
  have he : midpoint R p-midpoint R q=
      (midpoint R p-(r (0:Fin (n+3))).1)+((r (0:Fin (n+3))).1-midpoint R q):=by ring
  rw [he] at h
  have hh:=h.trans (abs_add_le _ _)
  rw [abs_sub_comm (midpoint R p) ((r (0:Fin (n+3))).1)] at hh
  linarith

theorem slab_compl_translation (n:ℕ)(R L:ℝ)(p:PIndex)(r:Phase (n+3)):
    r∈(slab n R L p)ᶜ ↔ r-pairMid n R p∈tailSet 0 L:=by
  change ¬ |(r (0:Fin (n+3))).1-midpoint R p| < L ↔
    L≤|((r-pairMid n R p) (0:Fin (n+3))).1|
  simp [Pi.sub_apply,pairMid_coord,not_lt]

theorem pair_tail_bound (n:ℕ)(R L:ℝ)(p:PIndex):
    (∫ r in (slab n R L p)ᶜ,‖pairG n R p r‖)≤
      2*(∫r in tailSet 0 L,‖pairH n p r‖):=by
  let a:=pairMid n R p
  let E:Phase (n+3)→ℝ:=(tailSet 0 L).indicator (fun r=>‖pairH n p r‖)
  have hE:Integrable E:=(pairH_integrable n p).norm.indicator (tailSet_measurable 0 L)
  have hC:Integrable (fun r:Phase (n+3)=>2*E (r-a)):=by
    simpa only [sub_eq_add_neg] using (hE.comp_add_right (-a)).const_mul (2:ℝ)
  have hpoint (r:Phase (n+3)):
      ((slab n R L p)ᶜ).indicator (fun r=>‖pairG n R p r‖) r≤2*E (r-a):=by
    by_cases h:r∈(slab n R L p)ᶜ
    · have ht: r-a∈tailSet 0 L:=(slab_compl_translation n R L p r).mp h
      rw [Set.indicator_of_mem h]
      simp only [E,Set.indicator_of_mem ht]
      exact pairG_bound n R p r
    · have ht:r-a∉tailSet 0 L:=fun hh=>h ((slab_compl_translation n R L p r).mpr hh)
      simp only [Set.indicator_of_notMem h,E,Set.indicator_of_notMem ht,mul_zero,le_refl]
  have hh := integral_mono
    ((pairG_integrable n R p).norm.indicator (slab_measurable n R L p).compl) hC hpoint
  change (∫r,((slab n R L p)ᶜ).indicator (fun r=>‖pairG n R p r‖) r)≤
      ∫r,2*E (r-a) at hh
  rw [integral_indicator (slab_measurable n R L p).compl,integral_const_mul] at hh
  simp_rw [sub_eq_add_neg] at hh
  rw [integral_add_right_eq_self E (-a)] at hh
  unfold E at hh
  rwa [integral_indicator (tailSet_measurable 0 L)] at hh

end
end F19
