/- Full licensed structural concentration: every arbitrarily near-quadratic
actual admissible family has a common-point crooked subfamily of density
one half minus an arbitrarily small error. -/
module
public import LicensedThreePoolFinal

@[expose] public section
namespace Erdos272Licensed
open Finset Filter Szabo272
open Real (log)

/-- Uniformly absorb a fixed smaller real power into ε N². -/
private lemma absorb_power (C ε a:ℝ)(hε:0<ε)(ha:a<2):
    ∀ᶠ N:ℕ in Filter.atTop,C*(N:ℝ)^a≤ε*(N:ℝ)^2:=by
  have hh:=Qi (a:=a) (b:=2) (C:=C/ε) ha
  filter_upwards [hh] with N h
  rw [Real.rpow_two] at h
  have hp:=mul_le_mul_of_nonneg_right h hε.le
  have he:(C/ε*(N:ℝ)^a)*ε=C*(N:ℝ)^a:=by
    field_simp [hε.ne'] <;> ring
  rw [he] at hp
  simpa only [mul_comm ((N:ℝ)^2) ε] using hp

private lemma absorb_linear (C ε:ℝ)(hε:0<ε):
    ∀ᶠ N:ℕ in Filter.atTop,C*(N:ℝ)≤ε*(N:ℝ)^2:=by
  filter_upwards [absorb_power C ε 1 hε (by norm_num)] with N h
  rwa [Real.rpow_one] at h

private lemma absorb_log_linear (C ε:ℝ)(hC:0≤C)(hε:0<ε):
    ∀ᶠ N:ℕ in Filter.atTop,C*(N:ℝ)*(log (N:ℝ)+2)≤ε*(N:ℝ)^2:=by
  have hp:=absorb_power C ε (11/10) hε (by norm_num)
  have hl:=Wr (ε:=(1:ℝ)/10) (by norm_num)
  filter_upwards [hp,hl,Filter.eventually_ge_atTop (1:ℕ)] with N h hlog hN
  have hpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hm: (N:ℝ)*(N:ℝ)^((1:ℝ)/10)=(N:ℝ)^((11:ℝ)/10):=by
    calc
      (N:ℝ)*(N:ℝ)^((1:ℝ)/10)=(N:ℝ)^(1:ℝ)*(N:ℝ)^((1:ℝ)/10):=by rw [Real.rpow_one]
      _=(N:ℝ)^((1:ℝ)+1/10):=(Real.rpow_add hpos _ _).symm
      _=_:=by norm_num
  have h' := mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hpos.le)
  have he:C*(N:ℝ)*(N:ℝ)^((1:ℝ)/10)=C*(N:ℝ)^((11:ℝ)/10):=by rw [mul_assoc,hm]
  rw [he] at h'
  exact h'.trans h

/-- After the licensed mixed-boundary theorem and the finite three-pool
saturation, the right interval family is negligible. -/
theorem eventually_right_mixed_dense (ε:ℝ)(hε:0<ε):
  ∀ᶠ N:ℕ in Filter.atTop,∀D:MixedFamilies N,
    D.unitAway.Nonempty→(∀B∈D.unitAway,B⊆Icc (D.center+1) N)→
    (N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
      (D.crooked.card:ℝ)+(D.centeredAP.card:ℝ)+(D.awayAP.card:ℝ)→
    (1/2-ε)*(N:ℝ)^2≤(D.crooked.card:ℝ):=by
  classical
  let r:ℝ:=min (ε/4) (1/4)
  let δ:ℝ:=r^4/1000000000
  let e:ℝ:=δ/16
  have hr:0<r:=lt_min (by positivity) (by norm_num)
  have hr4:r≤1/4:=min_le_right _ _
  have hrε:r≤ε/4:=min_le_left _ _
  have hδ:0<δ:=by positivity
  have he:0<e:=by positivity
  have hr2:r^2≤r/4:=by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr4)]
  have hr2one:r^2≤1:=by linarith only [hr2,hr4]
  have hrpow:r^4≤r^2:=by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2one)]
  have hδ1:δ≤1:=by dsimp only [δ];linarith only [hrpow,hr2one]
  have hδr:δ≤r/4:=by dsimp only [δ];linarith only [hrpow,hr2,hr.le]
  have he5:e≤5/100:=by dsimp only [e];linarith only [hδr,hr4]
  have hsmall:δ+δ≤r^4/100000000:=by
    dsimp only [δ]
    nlinarith only [show 0≤r^4 by positivity]
  have hfinal:2*δ+r^2/2≤ε:=by linarith only [hδr,hr2,hrε,hr.le]
  obtain ⟨K,hK⟩:=exists_nat_ge (200000000/r^4)
  have hboundary:=eventually_right_boundary e he
  have hpowerr:=absorb_power 100 (δ/4) (5/3) (by positivity) (by norm_num)
  have hlogerr:=absorb_log_linear 6 (δ/8) (by norm_num) (by positivity)
  have hlinerr:=absorb_linear 8 (δ/8) (by positivity)
  have hwiterr:=absorb_power (8*(512:ℝ)^6) δ (7/5) hδ (by norm_num)
  filter_upwards [hboundary,hpowerr,hlogerr,hlinerr,hwiterr,
    Filter.eventually_ge_atTop K,Filter.eventually_ge_atTop (100:ℕ)]
    with N hb hcont hlog hlin hwit hNK hN
  have hN1:1≤N:=by omega
  have hN2:2≤N:=by omega
  have hN0:0≤(N:ℝ):=by positivity
  have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hNbig:(200000000:ℝ)≤r^4*(N:ℝ):=by
    have hk:(K:ℝ)≤(N:ℝ):=by exact_mod_cast hNK
    have h:= (div_le_iff₀ (show 0<r^4 by positivity)).mp (hK.trans hk)
    nlinarith only [h]
  intro D hne hright hnear
  have hAwayNe:D.awayAP.Nonempty:=by
    obtain ⟨B,hB⟩:=hne
    exact ⟨B,D.unit_mem_away hB⟩
  obtain ⟨A,hA,hAmin⟩:=D.exists_shortest_away hAwayNe
  obtain ⟨B,hB,hBmin⟩:=D.exists_shortest_unit hne
  have hbound:=hb D A hA hAmin hne hright hnear
  have hc: (D.center:ℝ)≤δ*(N:ℝ):=by
    have heδ:e≤δ:=by dsimp only [e];linarith only [hδ]
    exact hbound.2.trans (mul_le_mul_of_nonneg_right heδ hN0)
  have hBge:(1/2-δ)*(N:ℝ)≤(B.card:ℝ):=by
    have hle:(A.card:ℝ)≤(B.card:ℝ):=by exact_mod_cast hAmin B (D.unit_mem_away hB)
    have heδ:e≤δ:=by dsimp only [e];linarith only [hδ]
    have hm:=mul_le_mul_of_nonneg_right (show 1/2-δ≤1/2-e by linarith only [heδ]) hN0
    exact (hm.trans hbound.1.le).trans hle
  have hPc:=D.right_centered_AP_upper hN1 hne hright
  have hPcMain:2*(N:ℝ)*(D.center:ℝ)≤(δ/8)*(N:ℝ)^2:=by
    have h:=mul_le_mul_of_nonneg_left hbound.2 (show 0≤2*(N:ℝ) by positivity)
    dsimp only [e] at h
    nlinarith only [h]
  have hPcSmall:(D.centeredAP.card:ℝ)≤(δ/4)*(N:ℝ)^2:=by
    linarith only [hPc,hPcMain,hlog]
  have hNon:=D.nonunit_AP_upper hN A.card hAmin e he.le he5 hbound.1.le
  have hNonMain:e^2/2*(N:ℝ)^2≤(δ/8)*(N:ℝ)^2:=by
    have hδsq:δ^2≤δ:=by
      nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have h: e^2/2≤δ/8:=by
      dsimp only [e]
      nlinarith only [hδsq,hδ.le]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hNonSmall:(D.nonunitAway.card:ℝ)≤(δ/4)*(N:ℝ)^2:=by
    linarith only [hNon,hNonMain,hlin]
  have hAwayPart:(D.awayAP.card:ℝ)=(D.unitAway.card:ℝ)+(D.nonunitAway.card:ℝ):=by
    exact_mod_cast D.away_partition
  have hnearUnit:(1/2-δ)*(N:ℝ)^2≤(D.crooked.card:ℝ)+(D.unitAway.card:ℝ):=by
    nlinarith only [hnear,hcont,hPcSmall,hNonSmall,hAwayPart,
      mul_nonneg hδ.le (sq_nonneg (N:ℝ))]
  have hBfull:=shortest_right_interval_near_full D hr hr4 hδ.le hδ.le
    hsmall hNbig hc hne hright hB hBmin hBge hnearUnit hwit
  have hB1:1≤B.card:=by
    have h:= (D.away_spec B (D.unit_mem_away hB)).2.1
    omega
  have hcm:D.center+B.card≤N:=by
    have h:=Finset.card_le_card (hright B hB)
    rw [Nat.card_Icc] at h
    have hb:=Finset.mem_Icc.mp D.center_mem
    omega
  have hJ:=D.unit_card_upper hN2 hright B.card hB1 hBmin hcm
  have hnon:0≤(N:ℝ)-(B.card:ℝ):=sub_nonneg.mpr (by exact_mod_cast (by omega:B.card≤N))
  have hD:(N:ℝ)-(B.card:ℝ)≤r*(N:ℝ):=by nlinarith only [hBfull]
  have hDsquare:=pow_le_pow_left₀ hnon hD 2
  have hJfinal:(D.unitAway.card:ℝ)≤r^2*(N:ℝ)^2/2+2*(N:ℝ):=by
    nlinarith only [hJ,hDsquare]
  have hlin':2*(N:ℝ)≤δ*(N:ℝ)^2:=by
    nlinarith only [hlin,mul_nonneg hδ.le (sq_nonneg (N:ℝ))]
  have hfin:=mul_le_mul_of_nonneg_right hfinal (sq_nonneg (N:ℝ))
  nlinarith only [hnearUnit,hJfinal,hlin',hfin]

/-- Licensed replacement for the full near-maximal crooked concentration
endpoint. The hypotheses are literal formal-conjectures admissibility and
a genuine near-extremal cardinality, not a combinatorial stand-in. -/
theorem eventually_centered_crooked_dense_licensed (ε:ℝ)(hε:0<ε):
  ∀ᶠ N:ℕ in Filter.atTop,∀F:Finset (Finset ℕ),
    Erdos272.IsArithInterSet N F→
    (N:ℝ)^2/2-(N:ℝ)≤(F.card:ℝ)→
    ∃c∈Icc 1 N,∃C⊆F,
      (∀S∈C,IsCrooked S ∧ c∈S) ∧
      (1/2-ε)*(N:ℝ)^2≤(C.card:ℝ):=by
  classical
  have hconc:=licensed_near_max_structure
  have honly:=eventually_centered_only_dense ε hε
  have hmixed:=eventually_right_mixed_dense ε hε
  have hNpow:=Qi (a:=1) (b:=(5:ℝ)/3) (C:=1) (by norm_num)
  filter_upwards [hconc,honly,hmixed,hNpow,Filter.eventually_ge_atTop (1:ℕ)]
    with N hC hOnly hMix hN53 hN
  rw [one_mul,Real.rpow_one] at hN53
  have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
  have hN53nn:0≤(N:ℝ)^((5:ℝ)/3):=by positivity
  intro F hF hnear
  obtain ⟨c,hc,hc_all,hlarge,hsmall,hpart,hunit⟩:=hC F hF hnear
  let Q:=smallCrookedRows N F
  let P:=centeredAPRows c F
  let A:=avoidingAPRows c F
  have hQsub:Q⊆F:=Finset.filter_subset _ _
  have hPsub:P⊆F:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hAsub:A⊆F:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hQspec:∀S∈Q,¬IsAP S ∧ c∈S:=by
    intro S hS
    exact ⟨(Finset.mem_filter.mp hS).2.2.1,hc_all S hS⟩
  have hPspec:∀S∈P,IsAP S ∧ 2≤S.card ∧ c∈S:=by
    intro S hS
    obtain ⟨hS',hSc⟩:=Finset.mem_filter.mp hS
    exact ⟨(Finset.mem_filter.mp hS').2.2,(Finset.mem_filter.mp hS').2.1,hSc⟩
  have hAspec:∀S∈A,IsAP S ∧ 2≤S.card ∧ c∉S:=by
    intro S hS
    obtain ⟨hS',hSc⟩:=Finset.mem_filter.mp hS
    exact ⟨(Finset.mem_filter.mp hS').2.2,(Finset.mem_filter.mp hS').2.1,hSc⟩
  have hdQP:Disjoint Q P:=by
    rw [Finset.disjoint_left]
    exact fun S hQ hP=>(hQspec S hQ).1 (hPspec S hP).1
  have hdQA:Disjoint Q A:=by
    rw [Finset.disjoint_left]
    exact fun S hQ hA=>(hQspec S hQ).1 (hAspec S hA).1
  have hdPA:Disjoint P A:=by
    rw [Finset.disjoint_left]
    exact fun S hP hA=>(hAspec S hA).2.2 (hPspec S hP).2.2
  have hFam:Erdos272.IsArithInterSet N (Q∪P∪A):=
    actual_admissible_subfamily hF (Finset.union_subset
      (Finset.union_subset hQsub hPsub) hAsub)
  let D:MixedFamilies N:=⟨c,Q,P,A,hc,hFam,hdQP,hdQA,hdPA,hQspec,hPspec,hAspec⟩
  have hnear3:(N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
       (Q.card:ℝ)+(P.card:ℝ)+(A.card:ℝ):=by
    change (F.card:ℝ)=((smallRows F).card:ℝ)+(P.card:ℝ)+(A.card:ℝ)+
      (Q.card:ℝ)+((largeCrookedRows N F).card:ℝ) at hpart
    linarith only [hnear,hlarge,hsmall,hpart,hN53,hN1,hN53nn]
  have hDense:(1/2-ε)*(N:ℝ)^2≤(Q.card:ℝ):=by
    rcases A.eq_empty_or_nonempty with hA0|hAne
    ·rw [hA0,Finset.card_empty,Nat.cast_zero,add_zero] at hnear3
     exact hOnly c P Q hc (actual_admissible_subfamily hF
        (Finset.union_subset hPsub hQsub)) hdQP.symm hPspec hQspec hnear3
    ·obtain ⟨B,hB,hst⟩:=hunit hAne
     have hne:D.unitAway.Nonempty:=⟨B,Finset.mem_filter.mpr ⟨hB,hst⟩⟩
     rcases D.unit_orientation with hleft|hright
     ·have hn':(N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
        (D.reflect.crooked.card:ℝ)+(D.reflect.centeredAP.card:ℝ)+(D.reflect.awayAP.card:ℝ):=by
          rw [D.reflect_cards.1,D.reflect_cards.2.1,D.reflect_cards.2.2]
          exact hnear3
      have hb:=hMix D.reflect (D.reflect_unit_nonempty hne) (D.reflect_right_unit hleft) hn'
      rw [D.reflect_cards.1] at hb
      exact hb
     ·exact hMix D hne hright hnear3
  refine ⟨c,hc,Q,hQsub,?_,hDense⟩
  intro S hS
  exact ⟨(crooked_iff_LTS ⟨c,(hQspec S hS).2⟩).mpr (hQspec S hS).1,
    (hQspec S hS).2⟩

#print axioms eventually_right_mixed_dense
#print axioms eventually_centered_crooked_dense_licensed
end Erdos272Licensed
