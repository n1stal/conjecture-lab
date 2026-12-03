module
public import StrictAllRadius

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

/-- Explicit algebraic choices for the dimension-uniform collar. -/
def explicitZeta(k:ℕ):ℝ:=min (1/8) ((projectionCollar k)^2/128)
def explicitDelta(k:ℕ):ℝ:=explicitZeta k/2
def explicitEta(k:ℕ):ℝ:=min (1/1000) (explicitDelta k/(33*((k:ℝ)+1)))
def explicitGradient(k:ℕ):ℝ:=gradientStep (entangledSeparableMargin ((explicitEta k)^2/2))
def explicitB(k:ℕ):ℝ:=noClipTailConstant k*(1+8*defectConstant k)
def explicitGeneralEpsilon(k:ℕ):ℝ:=
  min (1/8) (min (1/(2*explicitB k)) (min ((projectionCollar k)^2/16)
    (min ((projectionCollar k)^2/(32*simpleClipConstant k))
      (explicitGradient k*(projectionCollar k)^4/2048))))
def explicitTwoA:ℝ:=687+868*(2+momentConstant 4)
def explicitTwoB:ℝ:=217*(1+4*momentConstant 4)
def explicitTwoEpsilon:ℝ:=
  min (1/8) (min ((projectionCollar 2)^2/16)
    (min ((projectionCollar 2)^2/(32*explicitTwoA))
      ((projectionCollar 2)^4/(65536*explicitTwoB))))
def explicitEpsilon(k:ℕ):ℝ:=if k=2 then explicitTwoEpsilon else explicitGeneralEpsilon k

theorem explicit_general_parameters(k:ℕ):
    0<explicitEta k∧explicitEta k≤1/1000∧explicitDelta k<1∧0≤explicitZeta k∧explicitZeta k<1∧
    (explicitDelta k/(1-explicitDelta k))^2≤explicitZeta k∧
    33*((k:ℝ)+1)*explicitEta k≤explicitDelta k∧
    0<explicitGeneralEpsilon k∧explicitGeneralEpsilon k≤1/2∧
    2*explicitGeneralEpsilon k+2*explicitZeta k<1∧
    noClipTailConstant k*explicitGeneralEpsilon k+
      8*defectConstant k*(noClipTailConstant k*explicitGeneralEpsilon k)<1∧
    Real.sqrt (explicitGeneralEpsilon k)+
      Real.sqrt (generalClipError k (explicitEta k) (explicitZeta k) (explicitGeneralEpsilon k))≤projectionCollar k:=by
  let ρ:=projectionCollar k
  let ζ:=explicitZeta k
  let δ:=explicitDelta k
  let η:=explicitEta k
  let s:=explicitGradient k
  let B:=explicitB k
  let C:=simpleClipConstant k
  let e:=explicitGeneralEpsilon k
  have ρp:0<ρ:=projectionCollar_pos k
  have ρ1:ρ≤1:=min_le_left _ _
  have zp:0<ζ:=by unfold ζ explicitZeta;positivity [projectionCollar_pos k]
  have z8:ζ≤1/8:=min_le_left _ _
  have zR:ζ≤ρ^2/128:=min_le_right _ _
  have dp:0<δ:=by change 0<ζ/2;positivity
  have de:δ=ζ/2:=rfl
  have d2:δ≤1/2:=by linarith
  have d1:δ<1:=by linarith
  have dfrac:δ/(1-δ)≤ζ:=by
    apply (div_le_iff₀ (by linarith:0<1-δ)).2
    rw [de]
    nlinarith only [mul_nonneg zp.le (show 0≤1-ζ by linarith)]
  have dcomp:(δ/(1-δ))^2≤ζ:=by
    have q:0≤δ/(1-δ):=div_nonneg dp.le (by linarith)
    have a: (δ/(1-δ))^2≤ζ^2:=(sq_le_sq₀ q zp.le).2 dfrac
    nlinarith only [a,mul_nonneg zp.le (show 0≤1-ζ by linarith)]
  have ηp:0<η:=by
    change 0<min (1/1000) (δ/(33*((k:ℝ)+1)))
    positivity
  have η1:η≤1/1000:=min_le_left _ _
  have col:33*((k:ℝ)+1)*η≤δ:=by
    have q:η≤δ/(33*((k:ℝ)+1)):=min_le_right _ _
    have den:0<33*((k:ℝ)+1):=by positivity
    have q' := (le_div_iff₀ den).mp q
    simpa only [mul_comm η] using q'
  have sp:0<s:=by
    change 0<gradientStep (entangledSeparableMargin (η^2/2))
    apply gradientStep_pos
    unfold entangledSeparableMargin
    positivity
  have Bp:0<B:=by
    change 0<noClipTailConstant k*(1+8*defectConstant k)
    exact mul_pos (zero_lt_one.trans_le (tailConstant_ge_one k)) (by positivity [defectConstant_nonneg k])
  have Cp:0<C:=(by norm_num:0<(5:ℝ)).trans_le (clipConstant_ge_five k)
  have ep:0<e:=by
    change 0<min (1/8) (min (1/(2*B)) (min (ρ^2/16) (min (ρ^2/(32*C)) (s*ρ^4/2048))))
    positivity
  have e8:e≤1/8:=min_le_left _ _
  have eB:e≤1/(2*B):=(min_le_right _ _).trans (min_le_left _ _)
  have eR:e≤ρ^2/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eC:e≤ρ^2/(32*C):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have eS:e≤s*ρ^4/2048:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have scalar:B*e≤1/2:=by
    have v: e*(2*B)≤1:=(le_div_iff₀ (by positivity)).1 eB
    linarith only [v]
  have scalar':noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1:=by
    have ex:B*e=noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e):=by unfold B explicitB;ring
    linarith only [scalar,ex]
  have rootE:Real.sqrt e≤ρ/4:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt ep.le]
    nlinarith only [eR]
  have lin:C*e≤ρ^2/32:=by
    have v:e*(32*C)≤ρ^2:=(le_div_iff₀ (by positivity)).1 eC
    linarith only [v]
  have ratio:2*e/s≤ρ^4/1024:=by
    apply (div_le_iff₀ sp).2
    nlinarith only [eS]
  have root:Real.sqrt (2*e/s)≤ρ^2/32:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [ratio]
  have err:generalClipError k η ζ e≤ρ^2/8:=by
    change C*e+4*ζ+2*Real.sqrt (2*e/s)≤ρ^2/8
    linarith only [lin,zR,root]
  have errRoot:Real.sqrt (generalClipError k η ζ e)≤ρ/2:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (generalClipError_nonneg k η ζ e zp.le ep.le)]
    nlinarith only [err,sq_nonneg ρ]
  exact ⟨ηp,η1,d1,zp.le,by linarith,dcomp,col,ep,by linarith,by linarith,scalar',by linarith only [rootE,errRoot,ρp]⟩

theorem explicit_two_parameters:
    0<explicitTwoEpsilon∧explicitTwoEpsilon≤1/2∧relativeStabilityError (217*explicitTwoEpsilon)<1∧
    Real.sqrt explicitTwoEpsilon+Real.sqrt (twoClipError explicitTwoEpsilon)≤projectionCollar 2:=by
  let ρ:=projectionCollar 2
  let A:=explicitTwoA
  let B:=explicitTwoB
  let e:=explicitTwoEpsilon
  have ρp:0<ρ:=projectionCollar_pos 2
  have ρ1:ρ≤1:=min_le_left _ _
  have Ap:0<A:=by unfold A explicitTwoA;positivity [momentConstant_pos 4]
  have Bp:0<B:=by unfold B explicitTwoB;positivity [momentConstant_pos 4]
  have ep:0<e:=by
    change 0<min (1/8) (min (ρ^2/16) (min (ρ^2/(32*A)) (ρ^4/(65536*B))))
    positivity
  have e8:e≤1/8:=min_le_left _ _
  have eR:e≤ρ^2/16:=(min_le_right _ _).trans (min_le_left _ _)
  have eA:e≤ρ^2/(32*A):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eB:e≤ρ^4/(65536*B):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have lin:A*e≤ρ^2/32:=by
    have v:e*(32*A)≤ρ^2:=(le_div_iff₀ (by positivity)).1 eA
    linarith only [v]
  have quad:B*e≤ρ^4/65536:=by
    have v:e*(65536*B)≤ρ^4:=(le_div_iff₀ (by positivity)).1 eB
    linarith only [v]
  have br:Real.sqrt (B*e)≤ρ^2/256:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [quad]
  have ex:twoClipError e=A*e+8*Real.sqrt (B*e):=by
    unfold twoClipError relativeStabilityError A explicitTwoA
    rw [show (1+4*momentConstant 4)*(217*e)=B*e by unfold B explicitTwoB;ring]
    ring
  have err:twoClipError e≤ρ^2/16:=by rw [ex];linarith only [lin,br]
  have sqR:ρ^2≤1:=by
    simpa only [one_pow] using (sq_le_sq₀ ρp.le zero_le_one).2 ρ1
  have small:relativeStabilityError (217*e)<1:=by
    unfold twoClipError at err
    nlinarith only [err,sqR,ep]
  have rootE:Real.sqrt e≤ρ/4:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt ep.le]
    nlinarith only [eR]
  have rootErr:Real.sqrt (twoClipError e)≤ρ/4:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (twoClipError_nonneg e ep.le)]
    nlinarith only [err]
  exact ⟨ep,by linarith,small,by linarith only [rootE,rootErr,ρp]⟩



theorem explicit_two_schmidt_radius (m n:ℕ)(X:Mat (Fin m) (Fin n))
    (hx:X.PosSemidef)(hf:eFrob (X-1)≤2+explicitTwoEpsilon):schmidtK 2 X:=by
  let e:=explicitTwoEpsilon
  have params:=explicit_two_parameters
  change 0<e∧e≤1/2∧relativeStabilityError (217*e)<1∧
    Real.sqrt e+Real.sqrt (twoClipError e)≤projectionCollar 2 at params
  obtain ⟨ep,e1,hErr,hTotal⟩:=params
  change eFrob (X-1)≤2+e at hf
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


theorem explicit_general_schmidt_radius(k:ℕ)(hk3:3≤k)
    (m n:ℕ)(X:Mat (Fin m) (Fin n))(hx:X.PosSemidef)
    (hf:eFrob (X-1)≤(k:ℝ)+explicitGeneralEpsilon k):schmidtK k X:=by
  have hk:2≤k:=by omega
  let η:=explicitEta k
  let δ:=explicitDelta k
  let ζ:=explicitZeta k
  let e:=explicitGeneralEpsilon k
  have params:=explicit_general_parameters k
  change 0<η∧η≤1/1000∧δ<1∧0≤ζ∧ζ<1∧(δ/(1-δ))^2≤ζ∧
    33*((k:ℝ)+1)*η≤δ∧0<e∧e≤1/2∧2*e+2*ζ<1∧
    noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1∧
    Real.sqrt e+Real.sqrt (generalClipError k η ζ e)≤projectionCollar k at params
  obtain ⟨hη,hη1,hd1,hz,hz1,hcast,hcol,ep,e1,hsmall,hscalar,hTotal⟩:=params
  change eFrob (X-1)≤(k:ℝ)+e at hf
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


theorem explicit_epsilon_pos(k:ℕ):0<explicitEpsilon k:=by
  unfold explicitEpsilon
  split_ifs
  · exact explicit_two_parameters.1
  · obtain ⟨_,_,_,_,_,_,_,ep,_,_,_,_⟩:=explicit_general_parameters k
    exact ep

/-- Explicit positive algebraic enlargement, no nonconstructive choice
of a dimension-dependent constant. -/
theorem explicit_schmidt_radius(k:ℕ)(hk:2≤k)
    (m n:ℕ)(X:Mat (Fin m) (Fin n))(hx:X.PosSemidef)
    (hf:eFrob (X-1)≤(k:ℝ)+explicitEpsilon k):schmidtK k X:=by
  by_cases h:k=2
  · subst k
    exact explicit_two_schmidt_radius m n X hx (by simpa [explicitEpsilon] using hf)
  · exact explicit_general_schmidt_radius k (by omega) m n X hx (by simpa [explicitEpsilon,h] using hf)

theorem explicit_absolute_schmidt_purity(k:ℕ)(hk:2≤k)
    (m n:ℕ)(X:Mat (Fin m) (Fin n))(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:((k:ℝ)+explicitEpsilon k)<(Fintype.card (Fin m×Fin n):ℝ))
    (hp:purity X≤((Fintype.card (Fin m×Fin n):ℝ)-((k:ℝ)+explicitEpsilon k))⁻¹):
    ∀U:unitary (Mat (Fin m) (Fin n)),schmidtK k ((U:Mat (Fin m) (Fin n))*X*(U:Mat (Fin m) (Fin n))ᴴ):=by
  exact radius_to_absolute_purity k ((k:ℝ)+explicitEpsilon k)
    (fun Y hy hf=>explicit_schmidt_radius k hk m n Y hy hf) X hx ht hd hp

end
end SchmidtCollar
#print axioms SchmidtCollar.explicit_epsilon_pos
#print axioms SchmidtCollar.explicit_schmidt_radius
#print axioms SchmidtCollar.explicit_absolute_schmidt_purity
