module
public import SSPhaseExactBand
public import SSPhaseTwoArms

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- In a fixed step-two class both physical margin parities are fixed. -/
lemma phaseExact_two_parity {k n:ℕ} {F:Finset (Finset ℕ)} {S T:Finset ℕ}
    (hF:AdmissibleK k n F) (hS:S∈apDir F 2) (hT:T∈apDir F 2) :
    armL S%2=armL T%2 ∧ armR n S%2=armR n T%2 := by
  have hL:=phase_same_residue hF hS hT
  have hR:=(phase_hi_modEq_lo (mem_filter.mp hS).2).trans
    (hL.trans (phase_hi_modEq_lo (mem_filter.mp hT).2).symm)
  change phaseLo S%2=phaseLo T%2 at hL
  change phaseHi S%2=phaseHi T%2 at hR
  have hs:1≤phaseLo S := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
    (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hS).2)))).1
  have ht:1≤phaseLo T := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hT).1
    (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hT).2)))).1
  have hs':phaseHi S≤n := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
    (phaseHi_mem (phase_hasStep_nonempty (mem_filter.mp hS).2)))).2
  have ht':phaseHi T≤n := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hT).1
    (phaseHi_mem (phase_hasStep_nonempty (mem_filter.mp hT).2)))).2
  dsimp [armL,armR]
  omega

lemma phaseExact_parity_span {k n:ℕ} {F:Finset (Finset ℕ)} {Q:Finset ℕ}
    (hF:AdmissibleK k n F) (hQ:Q∈apDir F 2) :
    (armL Q%2+armR n Q%2)%2=(n-1)%2 := by
  have hs:1≤phaseLo Q := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hQ).1
    (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hQ).2)))).1
  have ht:phaseHi Q≤n := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hQ).1
    (phaseHi_mem (phase_hasStep_nonempty (mem_filter.mp hQ).2)))).2
  have he := phase_hi_modEq_lo (mem_filter.mp hQ).2
  change phaseHi Q%2=phaseLo Q%2 at he
  have hle := phaseHi_ge (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hQ).2))
  dsimp [armL,armR]
  omega

/-- Exact mixed constraints from the actual common progression, rather
than the weaker physical-span comparison. Both endpoint maxima are
rounded inward to the step-two residue lattice. -/
theorem phaseExact_mixed_margin {k n:ℕ} {F:Finset (Finset ℕ)} {P Q:Finset ℕ}
    (hk:2≤k) (hF:AdmissibleK k n F) (hP:P∈apDir F 1) (hQ:Q∈apDir F 2) :
    let lam:=armL Q%2
    let rho:=armR n Q%2
    max (marginRound lam (armL P)) (armL Q/2)+
      max (marginRound rho (armR n P)) (armR n Q/2)≤
      phaseExactT (n-1) (k-1) lam rho := by
  obtain ⟨hPF,hp⟩:=mem_filter.mp hP
  obtain ⟨hQF,hq⟩:=mem_filter.mp hQ
  have hne:P≠Q := by
    intro he
    rw [he] at hp
    have hh:=hasStep_unique hp hq
    omega
  have hc:=hF.2 P hPF Q hQF hne
  obtain ⟨d0,_,hprog⟩:=hF.1.2 hPF hQF hne
  obtain ⟨d,hd⟩:=hasStep_of_prog ⟨d0,hprog⟩ (hk.trans hc)
  obtain ⟨x,hx,hy⟩:=hasStep_adjacent_exists hd
  have hdvd:=hasStep_dvd_diff hq (mem_inter.mp hx).2 (mem_inter.mp hy).2 (by omega:x≤x+d)
  simp only [Nat.add_sub_cancel_left] at hdvd
  have hd2:2≤d := Nat.le_of_dvd hd.1 hdvd
  have hspan:=phase_span_self hk hd hc
  have hmul:=Nat.mul_le_mul_left (k-1) hd2
  let I:=P∩Q
  have hIlo:phaseLo I∈I := phaseLo_mem (phase_hasStep_nonempty hd)
  have hIhi:phaseHi I∈I := phaseHi_mem (phase_hasStep_nonempty hd)
  have hPL:=phaseLo_le (mem_inter.mp hIlo).1
  have hPR:=phaseHi_ge (mem_inter.mp hIhi).1
  have hQL:=phaseLo_le (mem_inter.mp hIlo).2
  have hQR:=phaseHi_ge (mem_inter.mp hIhi).2
  have hlI:1≤phaseLo I := (mem_Icc.mp (ext_row_ground hF hPF (mem_inter.mp hIlo).1)).1
  have hrI:phaseHi I≤n := (mem_Icc.mp (ext_row_ground hF hPF (mem_inter.mp hIhi).1)).2
  have hlP:1≤phaseLo P := (mem_Icc.mp (ext_row_ground hF hPF
    (phaseLo_mem (phase_hasStep_nonempty hp)))).1
  have hlQ:1≤phaseLo Q := (mem_Icc.mp (ext_row_ground hF hQF
    (phaseLo_mem (phase_hasStep_nonempty hq)))).1
  have hrP:phaseHi P≤n := (mem_Icc.mp (ext_row_ground hF hPF
    (phaseHi_mem (phase_hasStep_nonempty hp)))).2
  have hrQ:phaseHi Q≤n := (mem_Icc.mp (ext_row_ground hF hQF
    (phaseHi_mem (phase_hasStep_nonempty hq)))).2
  have hparL:=hasStep_modEq hq (mem_inter.mp hIlo).2
    (phaseLo_mem (phase_hasStep_nonempty hq))
  have hparR:=hasStep_modEq hq (mem_inter.mp hIhi).2
    (phaseHi_mem (phase_hasStep_nonempty hq))
  change phaseLo I%2=phaseLo Q%2 at hparL
  change phaseHi I%2=phaseHi Q%2 at hparR
  let lam:=armL Q%2
  let rho:=armR n Q%2
  let a:=armL I/2
  let b:=armR n I/2
  have hL : armL I=lam+2*a := by dsimp [lam,a,armL];omega
  have hR : armR n I=rho+2*b := by dsimp [rho,b,armR];omega
  have hu : marginRound lam (armL P)≤a := by
    unfold marginRound
    dsimp [armL] at *
    omega
  have hv : marginRound rho (armR n P)≤b := by
    unfold marginRound
    dsimp [armR] at *
    omega
  have ha : armL Q/2≤a := by dsimp [a,armL];omega
  have hb : armR n Q/2≤b := by dsimp [b,armR];omega
  have ht : a+b≤phaseExactT (n-1) (k-1) lam rho := by
    have hphys : 2*(k-1)+armL I+armR n I≤n-1 := by
      change (k-1)*d+phaseLo I≤phaseHi I at hspan
      dsimp [armL,armR]
      omega
    unfold phaseExactT
    omega
  dsimp only
  exact (Nat.add_le_add (max_le hu ha) (max_le hv hb)).trans ht

/-- Actual extremal arms and exact rounded unit rectangle. -/
theorem phaseExact_arm_data {k n:ℕ} {F:Finset (Finset ℕ)}
    (hk:2≤k) (hbig:2≤F.card) (hF:AdmissibleK k n F)
    (h1:(apDir F 1).Nonempty) (h2:(apDir F 2).Nonempty) :
    ∃ lam rho L R u v a b:ℕ,
      lam≤1 ∧ rho≤1 ∧ (lam+rho)%2=(n-1)%2 ∧
      L+R≤(n-1)-(k-1) ∧
      u=marginRound lam L ∧ v=marginRound rho R ∧
      a+b≤phaseExactT (n-1) (k-1) lam rho ∧
      u+b≤phaseExactT (n-1) (k-1) lam rho ∧
      v+a≤phaseExactT (n-1) (k-1) lam rho ∧
      (apDir F 1).card≤(exactRoundClip lam rho L R
        (phaseExactT (n-1) (k-1) lam rho)).card ∧
      (apDir F 2).card≤(a+1)*(b+1) := by
  classical
  obtain ⟨P,hP,hLP⟩ := (apDir F 1).exists_max_image armL h1
  obtain ⟨Q,hQ,hRQ⟩ := (apDir F 1).exists_max_image (armR n) h1
  obtain ⟨S,hS,hLS⟩ := (apDir F 2).exists_max_image armL h2
  obtain ⟨T,hT,hRT⟩ := (apDir F 2).exists_max_image (armR n) h2
  let lam:=armL S%2
  let rho:=armR n S%2
  let L:=armL P
  let R:=armR n Q
  let u:=marginRound lam L
  let v:=marginRound rho R
  let a:=armL S/2
  let b:=armR n T/2
  let V:=phaseExactT (n-1) (k-1) lam rho
  have hl:lam≤1 := by dsimp [lam];omega
  have hr:rho≤1 := by dsimp [rho];omega
  have hpar:(lam+rho)%2=(n-1)%2 := phaseExact_parity_span hF hS
  have hL : L+R≤(n-1)-(k-1) := by
    have hh:=phase_margin_cross hk hbig hF hP hQ
    change (k-1)*max 1 1+L+R≤n-1 at hh
    norm_num at hh
    omega
  have hST := phaseExact_two_parity hF hS hT
  have hTlam : armL T%2=lam := hST.1.symm
  have hTrho : armR n T%2=rho := hST.2.symm
  have hspan := phase_margin_cross hk hbig hF hS hT
  change (k-1)*max 2 2+armL S+armR n T≤n-1 at hspan
  norm_num at hspan
  have hA:armL S=lam+2*a := by dsimp [lam,a];omega
  have hB:armR n T=rho+2*b := by dsimp [b];omega
  have hab:a+b≤V := by dsimp [V,phaseExactT];omega
  have h12:=phaseExact_mixed_margin hk hF hP hT
  dsimp only at h12
  rw [hTlam,hTrho] at h12
  have hub:u+b≤V := by
    have hlt := le_max_left (marginRound lam (armL P)) (armL T/2)
    have hrt := le_max_right (marginRound rho (armR n P)) (armR n T/2)
    dsimp [u,L,b,V]
    omega
  have h21:=phaseExact_mixed_margin hk hF hQ hS
  dsimp only at h21
  have hva:v+a≤V := by
    have hlt:=le_max_right (marginRound lam (armL Q)) (armL S/2)
    have hrt:=le_max_left (marginRound rho (armR n Q)) (armR n S/2)
    dsimp [v,R,a,V,lam,rho] at *
    omega
  refine ⟨lam,rho,L,R,u,v,a,b,hl,hr,hpar,hL,rfl,rfl,hab,hub,hva,?_,?_⟩
  · apply card_le_card_of_injOn (fun U=>(armL U,armR n U)) _ (phase_arm_inj hF)
    intro U hU
    have hclip:=phaseExact_mixed_margin hk hF hU hS
    dsimp only at hclip
    have hlft:=le_max_left (marginRound lam (armL U)) (armL S/2)
    have hrgt:=le_max_left (marginRound rho (armR n U)) (armR n S/2)
    apply mem_exactRoundClip.mpr
    refine ⟨hLP U hU,hRQ U hU,?_⟩
    dsimp [lam,rho,V] at *
    omega
  · let B:=(range (a+1)).product (range (b+1))
    have hh:(apDir F 2).card≤B.card := by
      apply card_le_card_of_injOn (fun U=>(armL U/2,armR n U/2)) _ (phase_even_arm_inj hF)
      intro U hU
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hLS U hU))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hRT U hU)))⟩
    have hc : B.card=(a+1)*(b+1) := by simp [B,card_product]
    exact hh.trans_eq hc

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_mixed_margin
#print axioms SimonovitsSos.phaseExact_arm_data
