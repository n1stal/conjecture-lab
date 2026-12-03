module
public import TwoClipCases

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius Topology
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

theorem relativeStabilityError_cont : Continuous relativeStabilityError:=by
  unfold relativeStabilityError
  fun_prop
theorem twoClipError_cont : Continuous twoClipError:=by
  unfold twoClipError
  exact (continuous_const.mul continuous_id).add
    (continuous_const.mul (relativeStabilityError_cont.comp (continuous_const.mul continuous_id)))

def twoTotalError(e:ℝ):ℝ:=Real.sqrt e+Real.sqrt (twoClipError e)
theorem twoTotalError_cont : Continuous twoTotalError:=by
  unfold twoTotalError
  exact Real.continuous_sqrt.add (Real.continuous_sqrt.comp twoClipError_cont)

theorem exists_two_collar_epsilon:
    ∃e:ℝ,0<e∧e≤1/2∧relativeStabilityError (217*e)<1∧
      Real.sqrt e+Real.sqrt (twoClipError e)≤projectionCollar 2:=by
  let f:ℝ→ℝ:=fun e=>relativeStabilityError (217*e)
  have fc:Continuous f:=relativeStabilityError_cont.comp (continuous_const.mul continuous_id)
  have f0:f 0=0:=by unfold f relativeStabilityError;norm_num
  have g0:twoTotalError 0=0:=by unfold twoTotalError twoClipError relativeStabilityError;norm_num
  obtain ⟨r,rp,hr⟩:=Metric.continuousAt_iff.mp (twoTotalError_cont.continuousAt (x:=0))
    (projectionCollar 2) (projectionCollar_pos 2)
  obtain ⟨s,sp,hs⟩:=Metric.continuousAt_iff.mp (fc.continuousAt (x:=0)) 1 zero_lt_one
  let e:=min (min (r/2) (s/2)) (1/2)
  have ep:0<e:=by unfold e;positivity
  have e1:e≤1/2:=min_le_right _ _
  have er:e<r:=by
    have h:e≤r/2:=(min_le_left _ _).trans (min_le_left _ _)
    linarith
  have es:e<s:=by
    have h:e≤s/2:=(min_le_left _ _).trans (min_le_right _ _)
    linarith
  have dist0:dist e 0=e:=by rw [Real.dist_eq,sub_zero,abs_of_pos ep]
  have hf:=hs (x:=e) (by rwa [dist0])
  have hg:=hr (x:=e) (by rwa [dist0])
  rw [f0,Real.dist_eq,sub_zero] at hf
  rw [g0,Real.dist_eq,sub_zero] at hg
  refine ⟨e,ep,e1,?_,?_⟩
  · exact lt_of_le_of_lt (le_abs_self (f e)) hf
  · exact (le_abs_self (twoTotalError e)).trans hg.le

/-- A strictly larger dimension-uniform PSD-relative Frobenius ball for
Schmidt number at most two. Unlike the elementary radius-squared-two
bound, this establishes one positive improvement independent of both
local dimensions. No claim that the radius is optimal. -/
theorem strict_two_schmidt_radius:
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→
      eFrob (X-1)≤2+e→schmidtK 2 X:=by
  obtain ⟨e,ep,e1,hErr,hTotal⟩:=exists_two_collar_epsilon
  refine ⟨e,ep,?_⟩
  intro m n X hx hf
  by_cases hd:Fintype.card (Fin m×Fin n)≤2
  · exact PSD_SNk_of_dim X hx 2 hd
  have hD:2<Fintype.card (Fin m×Fin n):=lt_of_not_ge hd
  letI : Nonempty (Fin m×Fin n):=Fintype.card_pos_iff.mp (by omega)
  let p:Fin m×Fin n:=Classical.arbitrary _
  letI : Nonempty (Fin m):=⟨p.1⟩
  letI : Nonempty (Fin n):=⟨p.2⟩
  by_contra hn
  obtain ⟨H,hh,hb,ht,hneg⟩:=normalized_kBP_detector (k:=2) le_rfl X hx.isHermitian hn
  let U:=hh.eigenvectorUnitary
  let l:=hh.eigenvalues
  have hs:H=specM U l:=canonical_spec H hh
  have hb':twoBP (specM U l):=hs ▸ kBP_two le_rfl hb
  have hg:spectralGammaCondition 2 l:=witness_gamma_condition H hh hb ht
  obtain ⟨t,tp,ts,low,prox,neg⟩:=detector_clip_distance (k:=2) le_rfl hD H X hh hb ht hx hneg
  let b(i:Fin m×Fin n):ℝ:=clip t (l i)
  let B:=specM U b
  have bF:0≤eFrob (X-B):=by unfold eFrob;positivity
  have bound:∑i,(b i-1)^2≤2+e:=by
    change (∑i,(b i-1)^2)+eFrob (X-B)≤eFrob (X-1) at prox
    linarith
  have distB:eFrob (X-B)≤e:=by
    change 2≤∑i,(b i-1)^2 at low
    linarith
  obtain ⟨w,wc,close⟩:=twoBP_near_clipped_spectrum U l hb' hg hD t tp ts neg e ep.le e1 low bound hErr
  obtain ⟨Q,hQ,hproj⟩:=selected_column_projector U w 2 wc
  have hS:orthoCompProj Q=specM U (fun i=>if i∈w then 0 else 1):=
    complement_selected_spectral U w Q hproj
  have fS:‖B-orthoCompProj Q‖^2≤twoClipError e:=by
    rw [hS,specM_distance_sq]
    exact close
  have dB:‖X-B‖≤Real.sqrt e:=(sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [frob_sq_eFrob,Real.sq_sqrt ep.le];exact distB)
  have dS:‖B-orthoCompProj Q‖≤Real.sqrt (twoClipError e):=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt (twoClipError_nonneg e ep.le)])
  have near:‖X-orthoCompProj Q‖≤projectionCollar 2:=by
    rw [show X-orthoCompProj Q=(X-B)+(B-orthoCompProj Q) by abel]
    exact (norm_add_le _ _).trans ((add_le_add dB dS).trans hTotal)
  exact hn (all_holes_psd_collar le_rfl hD.le Q hQ X hx near)

end
end SchmidtCollar
#print axioms SchmidtCollar.strict_two_schmidt_radius
