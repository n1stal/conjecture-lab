/- Uniform finite quantitative saturation of the right-interval branch.
Proof of the three-pool reduction, using the
actual LTS witness pools and exact interval endpoint counts. -/
module
public import LicensedThreePoolGeometry

@[expose] public section
namespace Erdos272Licensed
open Finset Szabo272

/-- For a concentrated near-extremizer with all AP interval avoiders on
the right, a shortest interval cannot stay a fixed fraction short of the
whole ground. The error constants are deliberately conservative. -/
theorem shortest_right_interval_near_full {N:ℕ}(D:MixedFamilies N)
    {ε δ η:ℝ}(hε:0<ε)(hε4:ε≤1/4)(hδ:0≤δ)(hη:0≤η)
    (hsmall:δ+η≤ε^4/100000000)
    (hbig:(200000000:ℝ)≤ε^4*(N:ℝ))
    (hc:(D.center:ℝ)≤δ*(N:ℝ))
    (_hne:D.unitAway.Nonempty)
    (hright:∀B∈D.unitAway,B⊆Icc (D.center+1) N)
    {B_min:Finset ℕ}(hmin:B_min∈D.unitAway)
    (hmin_all:∀B∈D.unitAway,B_min.card≤B.card)
    (hmR:(1/2-δ)*(N:ℝ)≤(B_min.card:ℝ))
    (hnear:(1/2-δ)*(N:ℝ)^2≤
      (D.crooked.card:ℝ)+(D.unitAway.card:ℝ))
    (herr:8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)≤η*(N:ℝ)^2):
    (1-ε)*(N:ℝ)<(B_min.card:ℝ):=by
  classical
  let c:=D.center
  let m:=B_min.card
  let T:=N-c-m
  let q:=T/2
  let w:=Nat.floor (ε^2*(N:ℝ)/1000)
  have hcI:=Finset.mem_Icc.mp D.center_mem
  have hN1:1≤N:=by omega
  have hN0:0≤(N:ℝ):=by positivity
  have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hε2e:ε^2≤ε/4:=by
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε4)]
  have hε2one:ε^2≤1:=by linarith only [hε2e,hε4]
  have hε4e2:ε^4≤ε^2:=by
    nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε2one)]
  have hε4one:ε^4≤1:=hε4e2.trans hε2one
  have hE2Nbig:(200000000:ℝ)≤ε^2*(N:ℝ):=
    hbig.trans (mul_le_mul_of_nonneg_right hε4e2 hN0)
  have hENbig:(200000000:ℝ)≤ε*(N:ℝ):=by
    have h:=mul_le_mul_of_nonneg_right hε2e hN0
    linarith only [hE2Nbig,h]
  have hNbig:(200000000:ℝ)≤(N:ℝ):=hbig.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε4one hN0)
  have hN2:2≤N:=by exact_mod_cast (show (2:ℝ)≤(N:ℝ) by linarith only [hNbig])
  have hδe2:δ≤ε^2/100000000:=by linarith only [hsmall,hη,hε4e2]
  have hδtiny:δ≤1/100000000:=by linarith only [hδe2,hε2one]
  have hδN:δ*(N:ℝ)≤ε*(N:ℝ)/1000000:=by
    have h:=mul_le_mul_of_nonneg_right hδe2 hN0
    have h' := mul_le_mul_of_nonneg_right hε2e hN0
    nlinarith only [h,h',mul_nonneg hε.le hN0]
  have hm1:1≤m:=by
    have hB:=D.away_spec B_min (D.unit_mem_away hmin)
    dsimp [m]
    omega
  have hmle:N≥c+m:=by
    have hs:=Finset.card_le_card (hright B_min hmin)
    rw [Nat.card_Icc] at hs
    change m≤N+1-(c+1) at hs
    have hc':c≤N:=hcI.2
    omega
  have hSum:c+m+T=N:=by dsimp [T];omega
  have hSumR:(c:ℝ)+(m:ℝ)+(T:ℝ)=(N:ℝ):=by exact_mod_cast hSum
  have hcR:(c:ℝ)≤δ*(N:ℝ):=hc
  have hmRR:(1/2-δ)*(N:ℝ)≤(m:ℝ):=hmR
  have hminN:∀B∈D.unitAway,m≤B.card:=hmin_all
  by_contra hcontra
  have hmo:(m:ℝ)≤(1-ε)*(N:ℝ):=le_of_not_gt hcontra
  have hTlo:ε*(N:ℝ)-δ*(N:ℝ)≤(T:ℝ):=by nlinarith only [hSumR,hcR,hmo]
  have hThi:(T:ℝ)≤((1/2)+δ)*(N:ℝ):=by
    nlinarith only [hSumR,hmRR,show 0≤(c:ℝ) by positivity]
  have hq1:2*q≤T:=by dsimp [q];omega
  have hq2:T≤2*q+1:=by dsimp [q];omega
  have hq1R:2*(q:ℝ)≤(T:ℝ):=by exact_mod_cast hq1
  have hq2R:(T:ℝ)≤2*(q:ℝ)+1:=by exact_mod_cast hq2
  have hwup:(w:ℝ)≤ε^2*(N:ℝ)/1000:=Nat.floor_le (by positivity)
  have hwfloor:ε^2*(N:ℝ)/1000<(w:ℝ)+1:=Nat.lt_floor_add_one _
  have hwlow:ε^2*(N:ℝ)/2000≤(w:ℝ):=by linarith only [hwfloor,hE2Nbig]
  have hw1:1≤w:=by exact_mod_cast (show (1:ℝ)≤(w:ℝ) by linarith only [hwlow,hE2Nbig])
  have hwE:(w:ℝ)≤ε*(N:ℝ)/4000:=by
    have h:=mul_le_mul_of_nonneg_right hε2e hN0
    linarith only [hwup,h]
  have hqW:w≤q:=by
    have h:(w:ℝ)≤(q:ℝ):=by
      linarith only [hq2R,hTlo,hδN,hwE,hENbig]
    exact_mod_cast h
  have hq4:q+4*w≤T:=by
    have h:(q:ℝ)+4*(w:ℝ)≤(T:ℝ):=by
      linarith only [hq1R,hTlo,hδN,hwE,hENbig]
    exact_mod_cast h
  have hq2w:q+2*w≤T:=by omega
  have h2wT:2*w≤T:=by omega
  have hδNsmall:δ*(N:ℝ)≤(N:ℝ)/100000000:=by
    have h:=mul_le_mul_of_nonneg_right hδtiny hN0
    linarith only [h]
  have hqm:q≤m:=by
    have h:(q:ℝ)≤(m:ℝ):=by
      nlinarith only [hq1R,hThi,hmRR,hδNsmall,hN0]
    exact_mod_cast h
  have htq:T≤m+q:=by
    have h:(T:ℝ)≤(m:ℝ)+(q:ℝ):=by
      nlinarith only [hq2R,hThi,hmRR,hδNsmall,hNbig]
    exact_mod_cast h
  have hLlen:ε*(N:ℝ)/3≤((q+1-w:ℕ):ℝ):=by
    rw [Nat.cast_sub (by omega:w≤q+1),Nat.cast_add,Nat.cast_one]
    linarith only [hq2R,hTlo,hδN,hwE,hENbig]
  have hRlen:ε*(N:ℝ)/3≤((T-q-4*w:ℕ):ℝ):=by
    rw [Nat.cast_sub (by omega:4*w≤T-q),Nat.cast_sub (by omega:q≤T)]
    push_cast
    linarith only [hq1R,hTlo,hδN,hwE,hENbig]
  -- Saturation in the set of all possible intervals of length at least m.
  have hJsub:=D.unit_subset_candidates hright m hm1 hminN
  have hCand:=intervalCandidates_card_upper hN2 hmle
  have hJupper: (D.unitAway.card:ℝ)≤((N:ℝ)-(m:ℝ))^2/2+2*(N:ℝ):=
    D.unit_card_upper hN2 hright m hm1 hminN hmle
  have hCupper: (D.crooked.card:ℝ)≤(m:ℝ)*(N:ℝ)-(m:ℝ)^2/2+η*(N:ℝ)^2:=by
    have h:=D.crooked_hit_count hN1 (D.unit_mem_away hmin)
    change (D.crooked.card:ℝ)≤(m:ℝ)*(N:ℝ)-(m:ℝ)^2/2+
      8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5) at h
    linarith only [h,herr]
  have hJlower:((N:ℝ)-(m:ℝ))^2/2-(δ+η)*(N:ℝ)^2≤(D.unitAway.card:ℝ):=by
    nlinarith only [hnear,hCupper]
  have hClower:(m:ℝ)*(N:ℝ)-(m:ℝ)^2/2-δ*(N:ℝ)^2-2*(N:ℝ)≤
      (D.crooked.card:ℝ):=by
    nlinarith only [hnear,hJupper]
  have hpart:(((intervalCandidates N c m)\D.unitAway).card:ℝ)+(D.unitAway.card:ℝ)=
       ((intervalCandidates N c m).card:ℝ):=by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hJsub
  have hmissR:(((intervalCandidates N c m)\D.unitAway).card:ℝ)≤
      (δ+η)*(N:ℝ)^2+2*(N:ℝ):=by linarith only [hpart,hCand,hJlower]
  have hsmallN:=mul_le_mul_of_nonneg_right hsmall (sq_nonneg (N:ℝ))
  have h8N:8*(N:ℝ)≤4*(ε^4)*(N:ℝ)^2/100000000:=by
    have hp:=mul_le_mul_of_nonneg_right hbig hN0
    nlinarith only [hp]
  have hwSq:(ε^2*(N:ℝ)/2000)^2≤(w:ℝ)^2:=pow_le_pow_left₀ (by positivity) hwlow 2
  have hpositive:0<ε^4*(N:ℝ)^2:=by positivity
  have hmiss:((intervalCandidates N c m)\D.unitAway).card<w*w:=by
    have h:(((intervalCandidates N c m)\D.unitAway).card:ℝ)<(w:ℝ)*(w:ℝ):=by
      nlinarith only [hmissR,hsmallN,h8N,hwSq,hpositive]
    exact_mod_cast h
  have hp₁ := select_interval_box (N:=N) (c:=c) (m:=m) (w:=w) (x0:=0) (J:=D.unitAway) hm1 (by change 0+2*w≤T;omega) hmiss
  obtain ⟨x₁,z₁,_,hx₁,hz₁,hB₁⟩ := hp₁
  have hp₂ := select_interval_box (N:=N) (c:=c) (m:=m) (w:=w) (x0:=q) (J:=D.unitAway) hm1 (by change q+2*w≤T;exact hq2w) hmiss
  obtain ⟨x₂,z₂,hx₂,hx₂',hz₂,hB₂⟩ := hp₂
  have hp₃ := select_interval_box (N:=N) (c:=c) (m:=m) (w:=w) (x0:=T-2*w) (J:=D.unitAway) hm1 (by change T-2*w+2*w≤T;omega) hmiss
  obtain ⟨x₃,z₃,hx₃,hx₃',hz₃,hB₃⟩ := hp₃
  have hx₁':x₁<w:=by omega
  have hx₃'':x₃<T-w:=by omega
  let B₁:=probeInterval c m x₁ z₁
  let B₂:=probeInterval c m x₂ z₂
  let B₃:=probeInterval c m x₃ z₃
  let P₁:=Qj N c B₁
  let P₂:=Qj N c B₂
  let P₃:=Qj N c B₃
  let L:=(P₁∩P₃)\P₂
  let R:=P₂\(P₁∪P₃)
  have hLNat:(q+1-w)*(T-q-4*w)≤L.card:=
    three_probe_cross_lower hSum hw1 hqW hqm htq hq4 hx₁' hz₁ hx₂ hx₂' hz₂ hx₃ hx₃''
  have hLR:(ε*(N:ℝ))^2/9≤(L.card:ℝ):=by
    have hcast:((q+1-w:ℕ):ℝ)*((T-q-4*w:ℕ):ℝ)≤(L.card:ℝ):=by exact_mod_cast hLNat
    have hp:=mul_le_mul hLlen hRlen (by positivity) (by positivity)
    nlinarith only [hcast,hp]
  have hwidth:((Icc 1 N)\(B₁∪B₃)).card≤c+3*w+(T-m):=
    outer_probe_complement hSum h2wT hx₁' hx₃ hx₃''
  have hgapR:((T-m:ℕ):ℝ)≤2*δ*(N:ℝ):=by
    by_cases h:m≤T
    ·rw [Nat.cast_sub h]
     nlinarith only [hThi,hmRR]
    ·rw [Nat.sub_eq_zero_of_le (by omega:T≤m),Nat.cast_zero]
     positivity
  have hwidthR:(((Icc 1 N)\(B₁∪B₃)).card:ℝ)≤3*δ*(N:ℝ)+3*(w:ℝ):=by
    have hcast:(((Icc 1 N)\(B₁∪B₃)).card:ℝ)≤
      (c:ℝ)+3*(w:ℝ)+((T-m:ℕ):ℝ):=by exact_mod_cast hwidth
    linarith only [hcast,hgapR,hcR]
  have hRbound:(R.card:ℝ)≤(3*δ*(N:ℝ)+3*(w:ℝ))^2/2:=by
    have h:=middle_only_pairs_upper (N:=N) (c:=c) (B₁:=B₁) (B₂:=B₂) (B₃:=B₃)
    have hsq:=pow_le_pow_left₀ (show 0≤(((Icc 1 N)\(B₁∪B₃)).card:ℝ) by positivity) hwidthR 2
    change (R.card:ℝ)≤_ at h
    linarith only [h,hsq]
  have hP (x z:ℕ)(hz:z<w)(hB:probeInterval c m x z∈D.unitAway):
      ((Qj N c (probeInterval c m x z)).card:ℝ)≤
        (D.crooked.card:ℝ)+δ*(N:ℝ)^2+(N:ℝ)*(w:ℝ)+2*(N:ℝ):=by
    have hraw:=Wc N c D.center_mem (probeInterval c m x z)
      (D.away_erase_sub (D.unit_mem_away hB))
    rw [probeInterval_card hm1,Nat.cast_add] at hraw
    have hzW:(z:ℝ)≤(w:ℝ):=by exact_mod_cast hz.le
    have hp:=mul_le_mul_of_nonneg_left hzW hN0
    have hzM:0≤(m:ℝ)*(z:ℝ):=by positivity
    nlinarith only [hraw,hClower,hp,hzM,sq_nonneg (z:ℝ)]
  have hP₁:=hP x₁ z₁ hz₁ hB₁
  have hP₂:=hP x₂ z₂ hz₂ hB₂
  have hP₃:=hP x₃ z₃ hz₃ hB₃
  let E₁:=(Erdos272Eventual.poolMiss D.crooked (Qs c) P₁).card
  let E₂:=(Erdos272Eventual.poolMiss D.crooked (Qs c) P₂).card
  let E₃:=(Erdos272Eventual.poolMiss D.crooked (Qs c) P₃).card
  have hE₁:(E₁:ℝ)≤η*(N:ℝ)^2:=
    (D.pool_miss_bound hN1 (D.unit_mem_away hB₁)).trans herr
  have hE₂:(E₂:ℝ)≤η*(N:ℝ)^2:=
    (D.pool_miss_bound hN1 (D.unit_mem_away hB₂)).trans herr
  have hE₃:(E₃:ℝ)≤η*(N:ℝ)^2:=
    (D.pool_miss_bound hN1 (D.unit_mem_away hB₃)).trans herr
  have hthree:=Erdos272Eventual.three_pool_saturation D.crooked (Qs c)
    P₁ P₂ P₃ D.pairwise_witness E₁ E₂ E₃ le_rfl le_rfl le_rfl
  have hthreeR:(L.card:ℝ)+4*(D.crooked.card:ℝ)≤
    (R.card:ℝ)+2*(P₁.card:ℝ)+(P₂.card:ℝ)+(P₃.card:ℝ)+
      2*((E₁:ℝ)+(E₂:ℝ)+(E₃:ℝ)):=by exact_mod_cast hthree
  have hbudget:(ε*(N:ℝ))^2/9≤
    (3*δ*(N:ℝ)+3*(w:ℝ))^2/2+4*δ*(N:ℝ)^2+
      4*(N:ℝ)*(w:ℝ)+8*(N:ℝ)+6*η*(N:ℝ)^2:=by
    change (P₁.card:ℝ)≤_ at hP₁
    change (P₂.card:ℝ)≤_ at hP₂
    change (P₃.card:ℝ)≤_ at hP₃
    linarith only [hLR,hRbound,hP₁,hP₂,hP₃,hE₁,hE₂,hE₃,hthreeR]
  -- A single exact rational gate finishes the contradiction.
  have hδN2:=mul_le_mul_of_nonneg_right hδe2 hN0
  have hwidth_le:3*δ*(N:ℝ)+3*(w:ℝ)≤(4/1000)*ε^2*(N:ℝ):=by
    linarith only [hδN2,hwup,mul_nonneg (sq_nonneg ε) hN0]
  have hwidthSq: (3*δ*(N:ℝ)+3*(w:ℝ))^2≤
       ((4/1000)*ε^2*(N:ℝ))^2:=pow_le_pow_left₀ (by positivity) hwidth_le 2
  have hε4N2:=mul_le_mul_of_nonneg_right hε4e2 (sq_nonneg (N:ℝ))
  have hsumSmall:4*δ*(N:ℝ)^2+6*η*(N:ℝ)^2≤
      6*ε^2*(N:ℝ)^2/100000000:=by
    nlinarith only [hsmallN,hε4N2,mul_nonneg hδ (sq_nonneg (N:ℝ))]
  have hW:=mul_le_mul_of_nonneg_left hwup hN0
  have hpositive2:0<ε^2*(N:ℝ)^2:=by positivity
  nlinarith only [hbudget,hwidthSq,hε4N2,hsumSmall,hW,h8N,hpositive2]

#print axioms shortest_right_interval_near_full
end Erdos272Licensed
