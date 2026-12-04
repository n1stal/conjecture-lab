module
public import BaxterFixedApprox
public import BaxterBankParameters
public import BaxterFlatBank
public import NLFTStripInverse

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma normalized_flat_rate (n k:ℕ)(B:ℝ)(hn:0<n):
    (B/(bankSizeParam n k:ℝ))*(2*(n:ℝ)^(2*k+3))=bankDeltaParam n k B := by
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold bankSizeParam bankDeltaParam
  push_cast
  have hp:(n:ℝ)^(4*(k+1))=(n:ℝ)^(2*k+3)*(n:ℝ)^(2*k+1):=by
    rw [←pow_add,show 2*k+3+(2*k+1)=4*(k+1) by omega]
  rw [hp]
  field_simp [pow_ne_zero _ hn0]
  <;> ring

/-- Actual finite normalized exterior spectral pair with bounded off-diagonal
Wiener norm B>1, arbitrarily large diagonal Wiener norm, and both
circle deviations arbitrarily small. No unproved spectral factorization
or asymptotic randomness estimate is assumed. -/
theorem large_spectral_pair (s:Mode)(B M η:ℝ)(hB:1<B)(hη:0<η):
    ∃ N:ℕ,∃ p:LoopPair,
      StripBand N p ∧ pairDet s p=1 ∧ StripPositive p ∧
      StripAntiInverse p ∧ FiniteOuter p.a ∧
      Wnorm p.b=B ∧ M<Wnorm p.a ∧
      CircleBound (p.a-1) η ∧ CircleBound p.b η := by
  obtain ⟨k,hk,hmass⟩:=universalMass_unbounded B hB (M+2)
  obtain ⟨E,N0,hBank⟩:=exists_flat_dissociated k hk
  obtain ⟨n,hn0,hn3,hsmall,hq,hr,hbad,herr,hδ,hηr⟩:=
    choose_bank_parameters k hk B hB E N0 η hη
  have hn:0<n:=by omega
  let m:=bankSizeParam n k
  let C:=bankProjParam n E
  let δ:=bankDeltaParam n k B
  let u:=bankUParam n k B
  have hm:0<m:=by unfold m bankSizeParam;positivity
  have hC:1≤C:=by
    unfold C bankProjParam
    have hnR:3≤(n:ℝ):=by exact_mod_cast hn3
    nlinarith [show 0≤(E:ℝ) by positivity]
  obtain ⟨a,ε,hD,ha,hε,hflat⟩:=hBank n hn0 hn
  let c:ℝ:=B/(m:ℝ)
  have hc:0≤c:=by unfold c;positivity
  let b:=signedBank a ε c
  let X:=bankSymbol b
  have hbs:HasSupport b (fun j=>0≤j ∧ j≤(n^E:ℕ)):=signedBank_interval a ha ε c
  have hX:Band (n^E) X:=symbol_band_of_interval hbs
  have hbNorm:Wnorm b=B:=by
    have hD':Dissociated (2*(2*k)) a:=by convert hD using 1 <;> omega
    have h:=Wnorm_signedBank hD' ε hε c hc (by omega : 1≤2*k)
    change Wnorm b=(m:ℝ)*c at h
    rw [h]
    unfold c
    field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  have hbCircle:CircleBound b δ:=by
    have h:=signedBank_circle a ε c (2*(n:ℝ)^(2*k+3)) hc hflat
    change CircleBound b (c*(2*(n:ℝ)^(2*k+3))) at h
    dsimp only [c] at h
    rw [normalized_flat_rate n k B hn] at h
    exact h
  have hXCircle:CircleBound X u:=bankSymbol_circle hbCircle
  have hL:HalfCircleBound (n^E) C:=concreteHalfCircleBound n E hn3
  obtain ⟨g,hg,hgC,hfix⟩:=spectral_fixed s X (n^E) C u hX hXCircle hC hsmall hL
  have hRadius:fixedRadius C u<1:=by
    change 2*C*u<1
    exact hr.trans (by norm_num)
  obtain ⟨hOuter,v,hv,hvS⟩:=spectral_fixed_outer s X g (n^E) (fixedRadius C u)
    (symbol_reflect b) hg hgC hRadius hfix
  obtain ⟨Ω,hΩ,hz,hTop⟩:=bank_top_mass hD hm hk ε hε B (by linarith) s
  have hDiff:=fixed_hom_error s X (n^E) k hk C u hX hXCircle hC hsmall hL hq g hg hgC hfix
  have hmass2:=fixed_top_mass s X g k m hk Ω hΩ hz _ hDiff
  let p:LoopPair:=⟨1+g,b⟩
  have hp:StripBand (n^E) p:=⟨antiBand_add (antiBand_one _) hg,hbs⟩
  have hd:pairDet s p=1:=by
    have he:=spectral_fixed_det s X g (symbol_reflect b) hfix
    change (1+g)*reflect (1+g)-signL s*b*reflect b=1
    rw [he]
    unfold X bankSymbol
    ring
  have hPos:StripPositive p:=hOuter.2.1
  have hInv:StripAntiInverse p:=⟨v,hv,hvS⟩
  have hBig:M<Wnorm p.a:=by
    change M<Wnorm (1+g)
    change universalMass B k-(homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(m:ℝ)≤
      ∑ j∈Ω,‖coef (signedHom s X k) j‖ at hTop
    change (∑ j∈Ω,‖coef (signedHom s X k) j‖)≤Wnorm (1+g)+_ at hmass2
    change (homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(m:ℝ)≤1 at hbad
    change (m:ℝ)^k*(2*C*(k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1))≤1 at herr
    linarith
  refine ⟨n^E,p,hp,hd,hPos,hInv,hOuter,hbNorm,hBig,?_,?_⟩
  · change CircleBound (1+g-1) η
    rw [add_comm 1 g,add_sub_cancel_right]
    exact circle_weaken hgC hηr.le
  · exact circle_weaken hbCircle hδ.le

#print axioms large_spectral_pair
end BaxterNLFT
end

