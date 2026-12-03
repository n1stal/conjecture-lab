module
public import SimpleClipCases
public import CommonFactorResidual
public import EntangledClippedGamma
public import GammaMultiplierGradient

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

def generalClipError(k:ℕ)(η ζ e:ℝ):ℝ:=
  simpleClipConstant k*e+4*ζ+
    2*Real.sqrt (2*e/gradientStep (entangledSeparableMargin (η^2/2)))

theorem generalClipError_nonneg(k:ℕ)(η ζ e:ℝ)(hz:0≤ζ)(he:0≤e):
    0≤generalClipError k η ζ e:=by
  unfold generalClipError
  exact add_nonneg (add_nonneg (mul_nonneg ((by norm_num:0≤(5:ℝ)).trans
    (clipConstant_ge_five k)) he) (by positivity)) (by positivity)

theorem generalClipError_linear(k:ℕ)(η ζ e:ℝ)(hz:0≤ζ):
    simpleClipConstant k*e≤generalClipError k η ζ e:=by
  unfold generalClipError
  linarith only [hz,Real.sqrt_nonneg (2*e/gradientStep (entangledSeparableMargin (η^2/2)))]

/-- The only remaining clipping stratum, with k−1 clipped slots, is
treated by a quantitative geometric dichotomy in the actual clipped
eigenspace. Entangled directions give uniform noncommuting product
Gram multiplier inequalities; absence of such directions gives a
uniform common-factor system and the BP2 oblique pullback. -/
theorem gamma_penultimate_clip_near_ones [Nonempty A][Nonempty B]{k:ℕ}(hk:3≤k)
    (hd:k<Fintype.card (A×B))(U:unitary (Mat A B))(l:A×B→ℝ)(hb:kBP k (specM U l))
    (t:ℝ)(tp:0<t)(ts:clipScore l t=0)(hn:∃i,l i<0)
    (η δ ζ e:ℝ)(hη:0<η)(hη1:η≤1/1000)(hd1:δ<1)(hz:0≤ζ)(hz1:ζ<1)
    (hcast:(δ/(1-δ))^2≤ζ)(hcol:33*((k:ℝ)+1)*η≤δ)
    (he:0≤e)(he1:e≤1/2)(hsmall:2*e+2*ζ<1)
    (hDlo:(k:ℝ)≤∑i,(clip t (l i)-1)^2)
    (hDhi:∑i,(clip t (l i)-1)^2≤(k:ℝ)+e)
    (hm:(clipSet l t).card=k-1):
    ∃w:Finset (A×B),w.card=k∧
      (∑i,(clip t (l i)-(if i∈w then 0 else 1))^2)≤generalClipError k η ζ e:=by
  let K:=A×B
  let M:=clipSet l t
  let F:=freeSet l t
  let T:=∑i∈F,l i
  let S:=∑i∈F,l i^2
  let x(i:K):ℝ:=t*l i
  let L:=t^2*S
  let τ:=η^2/2
  let Q:=subspaceColumns U M
  have hM:M.card=k-1:=hm
  have hF:Mᶜ=F:=clip_free_complement l t
  have hQ:Qᴴ*Q=1:=subspaceColumns_iso U M
  have τp:0<τ:=by unfold τ;positivity
  obtain ⟨Tp,Sp,eq,hnegF,xmax,lsum,lsq,dist⟩:=normalized_clip_root_data l t tp ts hn
  change 0<T at Tp
  change 0<S at Sp
  change T=t*S at eq
  change ∀i∈F,x i≤1 at xmax
  change L=∑i∈F,x i at lsum
  change L=∑i∈F,x i^2 at lsq
  change (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L at dist
  rw [dist,hM,Nat.cast_sub (by omega:1≤k),Nat.cast_one] at hDlo hDhi
  have Llo:1≤L:=by linarith
  have Lhi:L≤1+e:=by linarith
  have const:5*e≤simpleClipConstant k*e:=mul_le_mul_of_nonneg_right (clipConstant_ge_five k) he
  have rpos:0<entangledSeparableMargin τ:=by unfold entangledSeparableMargin;positivity
  have hot:∃p∈F,(∑i∈F,(x i-(if i=p then 1 else 0))^2)≤generalClipError k η ζ e:=by
    by_cases hp:∃w:M→ℂ,mass w=1∧((1-τ) •(1:Matrix B B ℂ)-reducedB (Q*ᵥw)).PosSemidef
    · obtain ⟨w,hw,hwg⟩:=hp
      have tests:∀f:K→ℝ,(∑i∈F,(f i-1)^2)≤(entangledSeparableMargin τ)^2 →
          gamma 2 F (fun i=>x i*f i):=by
        intro f hf
        have h:=entangled_clipped_gamma_two (by omega:2≤k) hd U l hb M hM w hw τ τp hwg f
          (by rwa [hF])
        rw [hF] at h
        simpa only [x,mul_assoc] using gamma_scale h t tp.le
      obtain ⟨p,hp,hp'⟩:=gamma_two_multiplier_one_hot F x L e (entangledSeparableMargin τ)
        lsum lsq Llo Lhi he (by linarith) rpos xmax tests
      refine ⟨p,hp,?_⟩
      unfold generalClipError
      change (∑i∈F,(x i-(if i=p then 1 else 0))^2)≤e+2*Real.sqrt (2*e/gradientStep (entangledSeparableMargin (η^2/2))) at hp'
      linarith only [hp',const,he,hz]
    · have every:∀w:M→ℂ,mass w=1→
          ¬((1-η^2/2) •(1:Matrix B B ℂ)-reducedB (Q*ᵥw)).PosSemidef:=by
        intro w hw hg
        exact hp ⟨w,hw,hg⟩
      letI:Nonempty M:=Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,hM];omega)
      obtain ⟨P,hP,hdP⟩:=common_columns_tolerance Q hQ η hη hη1 every
      have qdim:Real.sqrt (Fintype.card M)≤(k:ℝ)+1:=by
        rw [Fintype.card_coe,hM,Nat.cast_sub (by omega:1≤k),Nat.cast_one]
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        have hkn:(1:ℝ)≤k:=by exact_mod_cast (by omega:1≤k)
        rw [Real.sq_sqrt (by linarith)]
        nlinarith only [sq_nonneg (k:ℝ),hkn]
      have pclose:‖P-Q‖≤δ:=by
        calc
          _≤Real.sqrt (Fintype.card M)*(33*η):=hdP
          _≤((k:ℝ)+1)*(33*η):=mul_le_mul_of_nonneg_right qdim (by positivity)
          _≤δ:=by nlinarith only [hcol]
      obtain ⟨p,hpF,dp⟩:=common_factor_clipped_one_hot hk U l hb M P hP δ ζ e
        pclose hd1 hz hz1 hcast he (by linarith) hsmall t T S tp Tp Sp
        (by rw [hF]) (by rw [hF]) eq Llo Lhi
      rw [hF] at hpF dp
      refine ⟨p,hpF,?_⟩
      unfold generalClipError
      change (∑i∈F,(x i-(if i=p then 1 else 0))^2)≤5*e+4*ζ at dp
      linarith only [dp,const,Real.sqrt_nonneg (2*e/gradientStep (entangledSeparableMargin (η^2/2)))]
  obtain ⟨p,hp,dp⟩:=hot
  let w:Finset K:={p}
  have ws:w⊆F:=by simpa [w] using hp
  obtain ⟨cc,dd⟩:=clipped_indicator_identity l t w ws
  refine ⟨M∪w,?_,?_⟩
  · rw [show (M∪w).card=M.card+w.card from cc,hM,show w.card=1 by simp [w]]
    omega
  · rw [show (∑i,(clip t (l i)-(if i∈M∪w then 0 else 1))^2)=
          ∑i∈F,(x i-(if i∈w then 1 else 0))^2 from dd]
    simpa only [w,mem_singleton] using dp

/-- Complete all-k spectral proximity, with a uniform scalar error and
no assumptions on local dimensions, eigenvalue ties, or orientations. -/
theorem gamma_near_clipped_spectrum [Nonempty A][Nonempty B]{k:ℕ}(hk:3≤k)
    (hd:k<Fintype.card (A×B))(U:unitary (Mat A B))(l:A×B→ℝ)(hb:kBP k (specM U l))
    (hg:spectralGammaCondition k l)
    (t:ℝ)(tp:0<t)(ts:clipScore l t=0)(hn:∃i,l i<0)
    (η δ ζ e:ℝ)(hη:0<η)(hη1:η≤1/1000)(hd1:δ<1)(hz:0≤ζ)(hz1:ζ<1)
    (hcast:(δ/(1-δ))^2≤ζ)(hcol:33*((k:ℝ)+1)*η≤δ)
    (he:0≤e)(he1:e≤1/2)(hsmall:2*e+2*ζ<1)
    (hscalar:noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1)
    (hDlo:(k:ℝ)≤∑i,(clip t (l i)-1)^2)
    (hDhi:∑i,(clip t (l i)-1)^2≤(k:ℝ)+e):
    ∃w:Finset (A×B),w.card=k∧
      (∑i,(clip t (l i)-(if i∈w then 0 else 1))^2)≤generalClipError k η ζ e:=by
  let K:=A×B
  let M:=clipSet l t
  let F:=freeSet l t
  let S:=∑i∈F,l i^2
  let L:=t^2*S
  obtain ⟨Tp,Sp,eq,hnegF,xmax,lsum,lsq,dist⟩:=normalized_clip_root_data l t tp ts hn
  change 0<S at Sp
  change (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L at dist
  have upper:(M.card:ℝ)+L≤(k:ℝ)+e:=by simpa only [dist] using hDhi
  have Lp:0<L:=by unfold L;positivity
  have mc:M.card≤k:=by
    by_contra! hh
    have e1:k+1≤M.card:=by omega
    have e2:((k:ℝ)+1)≤(M.card:ℝ):=by exact_mod_cast e1
    linarith
  by_cases h0:M.card=0
  · obtain ⟨w,wc,d⟩:=gamma_no_clip_near_ones hk hd l hg t tp ts hn e he he1 hDlo hDhi h0 hscalar
    exact ⟨w,wc,d.trans (generalClipError_linear k η ζ e hz)⟩
  by_cases hlast:M.card=k-1
  · exact gamma_penultimate_clip_near_ones hk hd U l hb t tp ts hn η δ ζ e hη hη1 hd1 hz hz1
      hcast hcol he he1 hsmall hDlo hDhi hlast
  by_cases hfull:M.card=k
  · obtain ⟨cc,dd⟩:=clipped_indicator_identity l t ∅ (empty_subset F)
    refine ⟨M,hfull,?_⟩
    change L=∑i∈F,(t*l i)^2 at lsq
    rw [show (∑i,(clip t (l i)-(if i∈M then 0 else 1))^2)=
          ∑i∈F,(t*l i)^2 by simpa [M,F] using dd,←lsq]
    rw [hfull] at upper
    have e1:L≤e:=by linarith
    have e2:e≤simpleClipConstant k*e:=by
      have q:=mul_le_mul_of_nonneg_right (clipConstant_ge_five k) he
      linarith
    exact e1.trans (e2.trans (generalClipError_linear k η ζ e hz))
  · obtain ⟨w,wc,d⟩:=gamma_middle_clip_near_ones hk hd l hg t tp ts hn e he he1
      hDlo hDhi (by omega:1≤M.card) (by omega:M.card≤k-2) hscalar
    exact ⟨w,wc,d.trans (generalClipError_linear k η ζ e hz)⟩
end
end SchmidtCollar
#print axioms SchmidtCollar.gamma_penultimate_clip_near_ones
#print axioms SchmidtCollar.gamma_near_clipped_spectrum
