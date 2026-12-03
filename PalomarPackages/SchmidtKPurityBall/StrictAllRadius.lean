module
public import LastClipCase
public import RadiusPurityTransfer

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius Topology
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000

theorem generalClipError_cont(k:ℕ)(η ζ:ℝ):Continuous (generalClipError k η ζ):=by
  unfold generalClipError
  exact ((continuous_const.mul continuous_id).add continuous_const).add
    (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).div_const _)))

/-- All parameters are selected using dimension-independent real
constants and elementary continuity at zero. This proves the existence
of one strictly positive improvement for each fixed k, uniformly
over both finite local dimensions. -/
theorem exists_general_collar_parameters(k:ℕ):
    ∃η δ ζ e:ℝ,0<η∧η≤1/1000∧δ<1∧0≤ζ∧ζ<1∧
    (δ/(1-δ))^2≤ζ∧33*((k:ℝ)+1)*η≤δ∧
    0<e∧e≤1/2∧2*e+2*ζ<1∧
    noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1∧
    Real.sqrt e+Real.sqrt (generalClipError k η ζ e)≤projectionCollar k:=by
  let ρ:=projectionCollar k
  have ρp:0<ρ:=projectionCollar_pos k
  let ζ:ℝ:=min (1/8) (ρ^2/128)
  have zp:0<ζ:=by unfold ζ;positivity
  have z8:ζ≤1/8:=min_le_left _ _
  have zR:ζ≤ρ^2/128:=min_le_right _ _
  let δ:ℝ:=min (1/2) (Real.sqrt ζ/2)
  have dp:0<δ:=by unfold δ;positivity
  have d2:δ≤1/2:=min_le_left _ _
  have dz:δ≤Real.sqrt ζ/2:=min_le_right _ _
  have d1:δ<1:=by linarith
  have dcomp:(δ/(1-δ))^2≤ζ:=by
    have q:δ/(1-δ)≤2*δ:=by
      apply (div_le_iff₀ (by linarith:0<1-δ)).mpr
      nlinarith only [mul_nonneg dp.le (show 0≤1-2*δ by linarith)]
    have r:δ/(1-δ)≤Real.sqrt ζ:=by linarith
    have rr:0≤δ/(1-δ):=div_nonneg dp.le (by linarith)
    have s: (δ/(1-δ))^2≤(Real.sqrt ζ)^2:=
      (sq_le_sq₀ rr (Real.sqrt_nonneg _)).mpr r
    rwa [Real.sq_sqrt zp.le] at s
  let η:ℝ:=min (1/1000) (δ/(33*((k:ℝ)+1)))
  have ep:0<η:=by unfold η;positivity
  have e1000:η≤1/1000:=min_le_left _ _
  have ecol:33*((k:ℝ)+1)*η≤δ:=by
    have q:η≤δ/(33*((k:ℝ)+1)):=min_le_right _ _
    have h:η*(33*((k:ℝ)+1))≤δ:=(le_div_iff₀ (by positivity)).mp q
    simpa only [mul_comm η] using h
  let F:ℝ→ℝ:=fun x=>noClipTailConstant k*x+8*defectConstant k*(noClipTailConstant k*x)
  have Fc:Continuous F:=by unfold F;fun_prop
  have F0:F 0=0:=by simp [F]
  let G:ℝ→ℝ:=fun x=>Real.sqrt x+Real.sqrt (generalClipError k η ζ x)
  have Gc:Continuous G:=Real.continuous_sqrt.add (Real.continuous_sqrt.comp (generalClipError_cont k η ζ))
  have G0:G 0≤ρ/2:=by
    have e0:generalClipError k η ζ 0=4*ζ:=by simp [generalClipError]
    unfold G
    rw [e0,Real.sqrt_zero,zero_add]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [zR,sq_nonneg ρ]
  obtain ⟨r,rp,hr⟩:=Metric.continuousAt_iff.mp (Gc.continuousAt (x:=0)) (ρ/2) (by positivity)
  obtain ⟨s,sp,hs⟩:=Metric.continuousAt_iff.mp (Fc.continuousAt (x:=0)) 1 zero_lt_one
  let e:=min (min (r/2) (s/2)) (1/8)
  have E:0<e:=by unfold e;positivity
  have E8:e≤1/8:=min_le_right _ _
  have er:e<r:=by
    have h:e≤r/2:=(min_le_left _ _).trans (min_le_left _ _)
    linarith
  have es:e<s:=by
    have h:e≤s/2:=(min_le_left _ _).trans (min_le_right _ _)
    linarith
  have dist0:dist e 0=e:=by rw [Real.dist_eq,sub_zero,abs_of_pos E]
  have hf:=hs (x:=e) (by rwa [dist0])
  have hg:=hr (x:=e) (by rwa [dist0])
  rw [F0,Real.dist_eq,sub_zero] at hf
  rw [Real.dist_eq] at hg
  refine ⟨η,δ,ζ,e,ep,e1000,d1,zp.le,by linarith,dcomp,ecol,E,by linarith,
    by linarith,?_,?_⟩
  · exact lt_of_le_of_lt (le_abs_self (F e)) hf
  · change G e≤ρ
    linarith only [le_abs_self (G e-G 0),hg,G0]

/-- For every fixed k≥2, one dimension-free positive epsilon strictly
enlarges the PSD-relative Hilbert--Schmidt squared radius k guaranteeing
Schmidt number≤k. Both local dimensions may be arbitrary; the definition
schmidtK is the actual finite cone of Schmidt-rank≤k pure projectors.
No optimality of the radius is asserted. -/
theorem strict_schmidt_radius(k:ℕ)(hk:2≤k):
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→
      eFrob (X-1)≤(k:ℝ)+e→schmidtK k X:=by
  by_cases eq:k=2
  · subst k
    exact strict_two_schmidt_radius
  have hk3:3≤k:=by omega
  obtain ⟨η,δ,ζ,e,hη,hη1,hd1,hz,hz1,hcast,hcol,ep,e1,hsmall,hscalar,hTotal⟩:=
    exists_general_collar_parameters k
  refine ⟨e,ep,?_⟩
  intro m n X hx hf
  by_cases hd:Fintype.card (Fin m×Fin n)≤k
  · exact PSD_SNk_of_dim X hx k hd
  have hD:k<Fintype.card (Fin m×Fin n):=lt_of_not_ge hd
  letI : Nonempty (Fin m×Fin n):=Fintype.card_pos_iff.mp (by omega)
  let p:Fin m×Fin n:=Classical.arbitrary _
  letI : Nonempty (Fin m):=⟨p.1⟩
  letI : Nonempty (Fin n):=⟨p.2⟩
  by_contra hn
  obtain ⟨H,hh,hb,ht,hneg⟩:=normalized_kBP_detector hk X hx.isHermitian hn
  let U:=hh.eigenvectorUnitary
  let l:=hh.eigenvalues
  have hs:H=specM U l:=canonical_spec H hh
  have hb':kBP k (specM U l):=hs ▸ hb
  have hg:spectralGammaCondition k l:=witness_gamma_condition H hh hb ht
  obtain ⟨t,tp,ts,low,prox,neg⟩:=detector_clip_distance hk hD H X hh hb ht hx hneg
  let b(i:Fin m×Fin n):ℝ:=clip t (l i)
  let B:=specM U b
  have bF:0≤eFrob (X-B):=by unfold eFrob;positivity
  have bound:∑i,(b i-1)^2≤(k:ℝ)+e:=by
    change (∑i,(b i-1)^2)+eFrob (X-B)≤eFrob (X-1) at prox
    linarith
  have distB:eFrob (X-B)≤e:=by
    change (k:ℝ)≤∑i,(b i-1)^2 at low
    linarith
  obtain ⟨w,wc,close⟩:=gamma_near_clipped_spectrum hk3 hD U l hb' hg t tp ts neg η δ ζ e
    hη hη1 hd1 hz hz1 hcast hcol ep.le e1 hsmall hscalar low bound
  obtain ⟨Q,hQ,hproj⟩:=selected_column_projector U w k wc
  have hS:orthoCompProj Q=specM U (fun i=>if i∈w then 0 else 1):=
    complement_selected_spectral U w Q hproj
  have fS:‖B-orthoCompProj Q‖^2≤generalClipError k η ζ e:=by
    rw [hS,specM_distance_sq]
    exact close
  have dB:‖X-B‖≤Real.sqrt e:=(sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [frob_sq_eFrob,Real.sq_sqrt ep.le];exact distB)
  have dS:‖B-orthoCompProj Q‖≤Real.sqrt (generalClipError k η ζ e):=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rwa [Real.sq_sqrt (generalClipError_nonneg k η ζ e hz ep.le)])
  have near:‖X-orthoCompProj Q‖≤projectionCollar k:=by
    rw [show X-orthoCompProj Q=(X-B)+(B-orthoCompProj Q) by abel]
    exact (norm_add_le _ _).trans ((add_le_add dB dS).trans hTotal)
  exact hn (all_holes_psd_collar hk hD.le Q hQ X hx near)

/-- Absolute all-k purity consequence under every global unitary:
for fixed k≥2, epsilon_k>0 is independent of the local dimensions.
This is strictly stronger than the sufficient 1/(D-k) threshold. -/
theorem strict_absolute_schmidt_purity(k:ℕ)(hk:2≤k):
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→X.trace=1→
      ((k:ℝ)+e)<(Fintype.card (Fin m×Fin n):ℝ)→
      purity X≤((Fintype.card (Fin m×Fin n):ℝ)-((k:ℝ)+e))⁻¹→
      ∀U:unitary (Mat (Fin m) (Fin n)),schmidtK k ((U:Mat (Fin m) (Fin n))*X*(U:Mat (Fin m) (Fin n))ᴴ):=by
  obtain ⟨e,ep,he⟩:=strict_schmidt_radius k hk
  refine ⟨e,ep,?_⟩
  intro m n X hx ht hd hp
  exact radius_to_absolute_purity k ((k:ℝ)+e) (he m n) X hx ht hd hp

end
end SchmidtCollar
#print axioms SchmidtCollar.strict_schmidt_radius
#print axioms SchmidtCollar.strict_absolute_schmidt_purity
