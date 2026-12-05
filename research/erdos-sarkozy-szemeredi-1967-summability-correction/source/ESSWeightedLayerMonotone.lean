module
public import ESSWeightedLayerBase

@[expose] public section
namespace ESS1967.WeightedLYM
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 400000
variable {α:Type*} [DecidableEq α]

/-- Exact mixture inequality, with zero absent weights allowed. -/
lemma rank_mix_compare {a b c d x y z v:ℝ}
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (hab:0<a+b) (hcd:0<c+d)
    (hy:y≤v) (hx:x≤v) (hz:c*x≤c*z) (hcross:b*c≤a*d):
    (a*x+b*y)/(a+b)≤(c*z+d*v)/(c+d):=by
  apply (div_le_div_iff₀ hab hcd).mpr
  calc
    _≤(a*x+b*v)*(c+d):=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hb)) hcd.le
    _≤(c*x+d*v)*(a+b):=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcross) (sub_nonneg.mpr hx)]
    _≤_:=mul_le_mul_of_nonneg_right (add_le_add hz le_rfl) hab.le

lemma layerAvg_insert {P:Finset α}{p:α}{w:α→ℝ}(hp:p∉P)
    (hw:∀q∈P,0<w q) (k:ℕ) (f:Finset α→ℝ):
    layerAvg (insert p P) w (k+1) f =
      (layerTotal P w (k+1)*layerAvg P w (k+1) f +
        (w p*layerTotal P w k)*layerAvg P w k (fun S=>f (insert p S))) /
        (layerTotal P w (k+1)+w p*layerTotal P w k):=by
  calc
    _=(layerMass P w (k+1) f + w p*layerMass P w k (fun S=>f (insert p S))) /
        (layerTotal P w (k+1)+w p*layerTotal P w k):=by
      unfold layerAvg
      rw [layerMass_insert hp,layerTotal_insert hp]
    _=_:=by
      rw [layerMass_eq_total_mul_avg hw (k+1) f,layerMass_eq_total_mul_avg hw k (fun S=>f (insert p S))]
      ring

/-- Stochastic monotonicity of elementary weighted layers. This is the
normalized matching property for positive product weights, proved directly
for real monotone observables, without introducing a random-chain object. -/
theorem layerAvg_mono_rank (P:Finset α) (w:α→ℝ) (hw:∀p∈P,0<w p)
    (f:Finset α→ℝ) (hf:Monotone f):
    ∀k<P.card,layerAvg P w k f≤layerAvg P w (k+1) f:=by
  classical
  induction P using Finset.induction_on generalizing f with
  | empty =>
    intro k hk
    simp at hk
  | insert p P hp ih =>
    have hwP:∀q∈P,0<w q:=fun q hq=>hw q (Finset.mem_insert_of_mem hq)
    have hwp:0<w p:=hw p (Finset.mem_insert_self _ _)
    let g:Finset α→ℝ:=fun S=>f (insert p S)
    have hg:Monotone g:=by
      intro S R hSR
      apply hf
      exact Finset.insert_subset_insert _ hSR
    intro k hk
    have hkP:k≤P.card:=by rw [Finset.card_insert_of_notMem hp] at hk;omega
    cases k with
    | zero =>
      rw [layerAvg_zero,←layerAvg_const hw (show 1≤(insert p P).card by omega) (f ∅)]
      exact layerAvg_mono_fun hw (fun S _ _=>hf (Finset.empty_subset S))
    | succ j =>
      have hj:j+1≤P.card:=hkP
      have hpos:(0:ℝ)<layerTotal P w (j+1):=layerTotal_pos hwP hj
      let a:=layerTotal P w (j+1)
      let b:=w p*layerTotal P w j
      let c:=layerTotal P w (j+2)
      let d:=w p*layerTotal P w (j+1)
      let x:=layerAvg P w (j+1) f
      let y:=layerAvg P w j g
      let z:=layerAvg P w (j+2) f
      let v:=layerAvg P w (j+1) g
      have ha:0≤a:=hpos.le
      have hb:0≤b:=mul_nonneg hwp.le (layerTotal_nonneg hwP _)
      have hc:0≤c:=layerTotal_nonneg hwP _
      have hd:0≤d:=mul_nonneg hwp.le hpos.le
      have hab:0<a+b:=add_pos_of_pos_of_nonneg hpos hb
      have hcd:0<c+d:=add_pos_of_nonneg_of_pos hc (mul_pos hwp hpos)
      have hy:y≤v:=ih hwP g hg j (by omega)
      have hx:x≤v:=layerAvg_mono_fun hwP (fun S _ _=>hf (Finset.subset_insert p S))
      have hz:c*x≤c*z:=by
        by_cases hcard:j+2≤P.card
        · apply mul_le_mul_of_nonneg_left _ hc
          exact ih hwP f hf (j+1) (by omega)
        · dsimp [c]
          rw [layerTotal_above (Nat.lt_of_not_ge hcard),zero_mul,zero_mul]
      have hcross:b*c≤a*d:=by
        have h:=layerTotal_logconcave P w hwP j
        have hm:=mul_le_mul_of_nonneg_left h hwp.le
        dsimp [a,b,c,d]
        nlinarith only [hm]
      rw [layerAvg_insert hp hwP j f,layerAvg_insert hp hwP (j+1) f]
      change (a*x+b*y)/(a+b)≤(c*z+d*v)/(c+d)
      exact rank_mix_compare ha hb hc hd hab hcd hy hx hz hcross

#print axioms layerAvg_mono_rank
end
end ESS1967.WeightedLYM
