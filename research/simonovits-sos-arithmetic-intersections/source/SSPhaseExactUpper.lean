module
public import SSPhaseExactGeometry

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- For every actual family with both native directions present in the
transition band, the combined size of those two classes obeys the exact
rounded integer bound. No assumption that the whole family is optimal. -/
theorem phaseExact_mixed_upper {k n:ℕ} {F:Finset (Finset ℕ)}
    (hk:2≤k) (hbig:2≤F.card) (hF:AdmissibleK k n F)
    (h1:(apDir F 1).Nonempty) (h2:(apDir F 2).Nonempty)
    (hb:ExactPhaseBand (n-1) (k-1)) :
    16*((((apDir F 1).card+(apDir F 2).card):ℕ):ℤ)≤
      phaseExactInterval16 (n-1) (k-1)+phaseExactR (n-1) (k-1) := by
  classical
  let X:=n-1
  let s:=k-1
  obtain ⟨lam,rho,L,R,u,v,a,b,hl,hr,hpar,hLR,hu,hv,hab,hub,hva,hA,hB⟩:=
    phaseExact_arm_data hk hbig hF h1 h2
  let T:=phaseExactT X s lam rho
  change a+b≤T at hab
  change u+b≤T at hub
  change v+a≤T at hva
  change L+R≤X-s at hLR
  change (apDir F 1).card≤(exactRoundClip lam rho L R T).card at hA
  have hau : u≤T := by omega
  have hav : v≤T := by omega
  obtain ⟨e,he,hep,hL⟩:=marginRound_top_represent (L:=L) hl
  obtain ⟨h,hh,hhp,hR⟩:=marginRound_top_represent (L:=R) hr
  rw [←hu] at hL hep
  rw [←hv] at hR hhp
  by_cases hz:T<u+v
  · have hb':(apDir F 2).card≤(T-v+1)*(T-u+1) :=
      hB.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [hL,hR] at hA hLR
    exact phaseExact_arm_score_le hb hl hr he hh hpar hau hav hLR hA hb' hz
  · have hz':u+v≤T := by omega
    have hLsum:L+R≤2*T+2 := by omega
    have hunit : (apDir F 1).card≤(L+1)*(R+1) := by
      have hc : (exactRoundClip lam rho L R T).card≤(phaseBox L R).card :=
        card_le_card (filter_subset _ _)
      have hbox : (phaseBox L R).card=(L+1)*(R+1) := by simp [phaseBox,card_product]
      exact hA.trans (hc.trans_eq hbox)
    have hunitZ : ((apDir F 1).card:ℤ)≤((L:ℤ)+1)*((R:ℤ)+1) := by exact_mod_cast hunit
    have htwoZ : ((apDir F 2).card:ℤ)≤((a:ℤ)+1)*((b:ℤ)+1) := by exact_mod_cast hB
    have hsum1 : ((L:ℤ)+1)+((R:ℤ)+1)≤2*((T:ℤ)+2) := by omega
    have hsum2 : ((a:ℤ)+1)+((b:ℤ)+1)≤(T:ℤ)+2 := by omega
    have hsq1:=pow_le_pow_left₀ (show 0≤((L:ℤ)+1)+((R:ℤ)+1) by positivity) hsum1 2
    have hsq2:=pow_le_pow_left₀ (show 0≤((a:ℤ)+1)+((b:ℤ)+1) by positivity) hsum2 2
    have hAM1:=sq_nonneg ((L:ℤ)-(R:ℤ))
    have hAM2:=sq_nonneg ((a:ℤ)-(b:ℤ))
    have hsmall : 16*((((apDir F 1).card+(apDir F 2).card):ℕ):ℤ)≤20*((T:ℤ)+2)^2 := by
      push_cast
      nlinarith only [hunitZ,htwoZ,hsq1,hsq2,hAM1,hAM2]
    exact hsmall.trans (exactPhaseBand_best_gt_small hb hl hr).le

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_mixed_upper
