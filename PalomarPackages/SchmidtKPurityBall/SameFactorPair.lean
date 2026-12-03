module
public import ProductWedge

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {K A B I:Type*}[Fintype K][Fintype A][Fintype B][Fintype I]
  [DecidableEq K][DecidableEq A][DecidableEq B][DecidableEq I]

theorem norm_linf_symm(v w:K→ℂ):‖linf v w‖=‖linf w v‖:=by
  rw [←linf_conj v w,Complex.norm_conj]
theorem unit_product_near_orth (p p' q q':K→ℂ)
    (hp:eNorm p=1)(hp':eNorm p'=1)(hq:eNorm q=1)(hq':eNorm q'=1)
    (horth:linf q q'=0)(η:ℝ)(hη:0≤η)
    (h1:eNorm (p-q)≤η)(h2:eNorm (p'-q')≤η):‖linf p p'‖≤2*η:=by
  have e:linf p p'=linf (p-q) p'+linf q (p'-q'):=by
    rw [linf_sub_left,linf_sub_right,horth]
    ring
  rw [e]
  have hb1:=linf_cauchy (p-q) p'
  have hb2:=linf_cauchy q (p'-q')
  rw [hp',mul_one] at hb1
  rw [hq,one_mul] at hb2
  exact (norm_add_le _ _).trans (by linarith)
theorem normalized_sum_near (p p' q q':K→ℂ)(η:ℝ)(hη:0≤η)
    (h1:eNorm (p-q)≤η)(h2:eNorm (p'-q')≤η):
    eNorm (holeFrameScale •(p+p')-holeFrameScale •(q+q'))≤2*η:=by
  rw [←smul_sub,show p+p'-(q+q')=(p-q)+(p'-q') by abel,eNorm_smul]
  calc
    _ ≤ ‖holeFrameScale‖*(eNorm (p-q)+eNorm (p'-q')):=
      mul_le_mul_of_nonneg_left (eNorm_add _ _) (norm_nonneg _)
    _ ≤ 1*(η+η):=
      mul_le_mul holeFrameScale_norm_le (by linarith) (add_nonneg (eNorm_nonneg _) (eNorm_nonneg _)) zero_le_one
    _ = _:=by ring

theorem one_overlap_large {α β η:ℝ}(hη:0≤η)(he:η≤1/1000)
    (ha:0≤α)(ha1:α≤1)(hb:0≤β)(hb1:β≤1)
    (hp:α*β≤2*η)(hw:(1-α^2)*(1-β^2)≤324*η^2):
    (1/2≤α∧β≤4*η∧1-α^2≤432*η^2)∨
    (1/2≤β∧α≤4*η∧1-β^2≤432*η^2):=by
  have hs:η^2≤1/1000000:=by
    exact (sq_le_sq₀ hη (by norm_num:0≤(1/1000:ℝ))).mpr he |>.trans (by norm_num)
  have hsA:0≤1-α^2:=by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hsB:0≤1-β^2:=by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1)]
  have hsmall:α≤1/2∨β≤1/2:=by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn.1) (sub_pos.mpr hn.2)]
  rcases hsmall with hA|hB
  · right
    have h3:3/4≤1-α^2:=by nlinarith [mul_nonneg ha (sub_nonneg.mpr hA)]
    have h4:1-β^2≤432*η^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr h3) hsB]
    have h5:1/2≤β:=by
      by_contra! hcontra
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hcontra.le)]
    have h6:α≤4*η:=by nlinarith [mul_nonneg ha (sub_nonneg.mpr h5)]
    exact ⟨h5,h6,h4⟩
  · left
    have h3:3/4≤1-β^2:=by nlinarith [mul_nonneg hb (sub_nonneg.mpr hB)]
    have h4:1-α^2≤432*η^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr h3) hsA]
    have h5:1/2≤α:=by
      by_contra! hcontra
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hcontra.le)]
    have h6:β≤4*η:=by nlinarith [mul_nonneg hb (sub_nonneg.mpr h5)]
    exact ⟨h5,h6,h4⟩
theorem phase_margin_of_overlap (a c:K→ℂ)(ha:eNorm a=1)(hc:eNorm c=1)
    {η:ℝ}(hη:0≤η)(h:1-‖linf a c‖^2≤432*η^2):
    ∃z:ℂ,‖z‖=1∧eNorm (a-z •c)≤32*η:=by
  obtain ⟨z,hz,hd⟩:=eNorm_phase a c
  refine ⟨z,hz,?_⟩
  rw [←eNorm_sq a,←eNorm_sq c,ha,hc] at hd
  have h1:=linf_cauchy a c
  rw [ha,hc,one_mul] at h1
  apply (sq_le_sq₀ (eNorm_nonneg _) (by positivity:0≤32*η)).mp
  nlinarith [mul_nonneg (norm_nonneg (linf a c)) (sub_nonneg.mpr h1),hd,h]

theorem same_factor_pair (a c:A→ℂ)(b d:B→ℂ)(q q':A×B→ℂ)
    (ha:eNorm a=1)(hc:eNorm c=1)(hb:eNorm b=1)(hd:eNorm d=1)
    (hq:eNorm q=1)(hq':eNorm q'=1)(horth:linf q q'=0)
    {η:ℝ}(he:0≤η)(he':η≤1/1000)
    (hnear:eNorm (prodVec a b-q)≤η)(hnear':eNorm (prodVec c d-q')≤η)
    (hsum:∃x:A→ℂ,∃y:B→ℂ,eNorm x=1∧eNorm y=1∧
      eNorm (holeFrameScale •(q+q')-prodVec x y)≤η):
    (1/2≤‖linf a c‖ ∧ ‖linf b d‖≤4*η ∧
      ∃z:ℂ,‖z‖=1∧eNorm (a-z •c)≤32*η)∨
    (1/2≤‖linf b d‖ ∧ ‖linf a c‖≤4*η ∧
      ∃z:ℂ,‖z‖=1∧eNorm (b-z •d)≤32*η):=by
  obtain ⟨x,y,hx,hy,hxy⟩:=hsum
  have h1:eNorm (prodVec a b)=1:=by rw [eNorm_product,ha,hb,one_mul]
  have h2:eNorm (prodVec c d)=1:=by rw [eNorm_product,hc,hd,one_mul]
  have hp:=unit_product_near_orth _ _ q q' h1 h2 hq hq' horth η he hnear hnear'
  rw [SchmidtTwo.linf_tensor,norm_mul] at hp
  have hN:=normalized_sum_near _ _ q q' η he hnear hnear'
  have hw:=product_sum_wedge_bound a c b d ha hc hb hd _ x y hx hy he hN hxy
  have hA:=linf_cauchy a c
  have hB:=linf_cauchy b d
  rw [ha,hc,one_mul] at hA
  rw [hb,hd,one_mul] at hB
  rcases one_overlap_large he he' (norm_nonneg _) hA (norm_nonneg _) hB hp hw with h|h
  · exact Or.inl ⟨h.1,h.2.1,phase_margin_of_overlap a c ha hc he h.2.2⟩
  · exact Or.inr ⟨h.1,h.2.1,phase_margin_of_overlap b d hb hd he h.2.2⟩

theorem phase_near_orth (a c q:K→ℂ)(hq:eNorm q=1)(z:ℂ)(hz:‖z‖=1)
    {η:ℝ}(h:‖linf c q‖≤4*η)(hd:eNorm (a-z •c)≤32*η):‖linf a q‖≤36*η:=by
  have e:linf a q=linf (a-z •c) q+conj z*linf c q:=by
    rw [linf_sub_left,linf_smul_l]
    ring
  rw [e]
  have h1:=linf_cauchy (a-z •c) q
  rw [hq,mul_one] at h1
  have h2:‖conj z*linf c q‖=‖linf c q‖:=by rw [norm_mul,Complex.norm_conj,hz,one_mul]
  exact (norm_add_le _ _).trans (by linarith)

end
end SchmidtCollar
#print axioms SchmidtCollar.same_factor_pair
