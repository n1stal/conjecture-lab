module
public import F19Proof.PhysicalTranslation
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Filter Set
open scoped BigOperators ENNReal Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

/-- L1 continuity of ordinary translations on the actual finite-dimensional
Lebesgue space, obtained from the general Mathlib measure-preserving composition theorem. -/
theorem l1_translate_continuous {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H):
    Continuous (fun u:Phase m=>∫ r:Phase m,‖H (r+u)-H r‖):=by
  let T : C(Phase m,C(Phase m,Phase m)) :=
    (ContinuousMap.mk (fun a:Phase m×Phase m=>a.2+a.1)
      (continuous_snd.add continuous_fst)).curry
  have hT (u:Phase m):MeasurePreserving (T u) volume volume:=
    measurePreserving_add_right volume u
  let F : Phase m→Lp ℂ 1 (volume : Measure (Phase m)) :=
    fun u=>Lp.compMeasurePreserving (T u) (hT u) (hH.toL1 H)
  have hc : Continuous F := by
    unfold F
    exact Continuous.compMeasurePreservingLp continuous_const T.continuous hT (by norm_num)
  have hcoe (u:Phase m) : (F u : Phase m→ℂ) =ᵐ[volume] (fun r=>H (r+u)):=by
    exact (Lp.coeFn_compMeasurePreserving (hH.toL1 H) (hT u)).trans
      ((hT u).quasiMeasurePreserving.ae_eq_comp hH.coeFn_toL1)
  have he (u:Phase m):‖F u-F 0‖=∫ r:Phase m,‖H (r+u)-H r‖:=by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F u) (F 0),hcoe u,hcoe 0] with r hr h1 h2
    change ‖(F u-F 0) r‖=_
    rw [hr]
    change ‖(F u) r-(F 0) r‖=_
    rw [h1,h2,add_zero]
  simp_rw [←he]
  exact (hc.sub continuous_const).norm

def momentumShift {m:ℕ}(i:Fin m)(t:ℝ):Phase m:=fun j=>(0,if j=i then t else 0)

theorem momentumShift_continuous {m:ℕ}(i:Fin m):
    Continuous (momentumShift i):=by
  unfold momentumShift
  apply continuous_pi
  intro j
  by_cases h:j=i <;> simp [h] <;> fun_prop

theorem momentumShift_zero {m:ℕ}(i:Fin m):momentumShift i 0=0:=by
  funext j; simp [momentumShift]
theorem momentumShift_coordinate {m:ℕ}(i:Fin m)(t:ℝ)(r:Phase m):
    ((r+momentumShift i t) i).2=(r i).2+t:=by
  simp [momentumShift,Pi.add_apply]

theorem l1_momentum_small {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(i:Fin m)
    (ε:ℝ)(hε:0<ε):
    ∃ δ:ℝ,0<δ ∧ ∀t:ℝ,|t|<δ→
      (∫ r:Phase m,‖H (r+momentumShift i t)-H r‖)≤ε:=by
  have h := (l1_translate_continuous H hH).comp (momentumShift_continuous i)
  have hc : ContinuousAt (fun t:ℝ=>∫ r:Phase m,‖H (r+momentumShift i t)-H r‖) 0 :=
    h.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ,hδ,hsmall⟩:=hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have hh:=hsmall (by simpa [Real.dist_eq] using ht)
  simp [momentumShift_zero,Real.dist_eq] at hh
  exact (le_abs_self _).trans hh.le

end
end F19
