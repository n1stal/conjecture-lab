/- Source-only modular derivative of the Apache-2.0 licensed Left to Solve
proof of Szabó's original arithmetic-intersection asymptotic theorem.
Original solver @gdyan2022, repo lefttosolve2/open-math-agents,
proofs/Erdos272.erdos_272.variants.szabo.lean, raw source SHA256
8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6.
Modifications: split at full declaration boundaries, expose formerly
file-private helpers across modules, remove terminal OMA task macro.
All reused mathematical bodies remain those of the credited author.
Preserve the repository Apache LICENSE and exact immutable upstream commit.
This new module layout is source-only, not a compiled receipt. -/
module
public import Szabo272LicensedPart32

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vb (N c:ℕ) (hN:1000≤ N) (hc:c∈Icc 1 N)
  (Q_c P_c P_nc:Zf (Zf ℕ))
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjQP:Disjoint Q_c P_c) (hdisjQN:Disjoint Q_c P_nc) (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPnc:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(N:ℝ)^2/2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤ log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only[hlog2_ge]
 have h1sq:(1:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith only[hlog2_ge]
 have hsubQ:∀ S∈Q_c,S⊆Icc 1 N:=fun S hS =>
  Zy.mp (hF.1 (Ze _ (Ze _ hS)))
 have hsubP:∀ A∈P_c,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Ze _ (Zg _ hA)))
 have hsubN:∀ A∈P_nc,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Zg _ hA))
 rcases P_nc.eq_empty_or_nonempty with rfl|hPnc_ne
 ·simp only[card_empty,Nat.cast_zero,add_zero]
  have hPQ:Zt N (P_c∪Q_c):=by
   have:P_c∪Q_c=Q_c∪P_c∪∅:=by ext x;simp[or_comm]
   rw[this];exact hF
  have hmx:=Vj N c hN1 hc P_c Q_c hPQ hdisjQP.symm hPc hQc
  have herr:200*(N:ℝ)*(log (N:ℝ)+2)^2 ≤500*(N:ℝ)*(log (N:ℝ)+2)^2+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
   have:(0:ℝ)≤8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by positivity
   nlinarith
  linarith only[hmx,herr]
 have hImg_ne:(P_nc.image card).Nonempty:=hPnc_ne.image _;set m_nat:=(P_nc.image card).min' hImg_ne;obtain⟨A_min,hAmin,hAmin_card⟩:=Zi.mp (min'_mem _ hImg_ne)
 have hm_le:∀ A∈P_nc,m_nat≤ A.card:=fun A hA =>
  min'_le _ _ (Zi.mpr ⟨A,hA,rfl⟩)
 by_cases hm_small:m_nat≤ N/12+1
 ·have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
  have hAmin_erase:A_min⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc A_min hAmin).2.2 (h ▸ hx),hsubN A_min hAmin hx⟩
  have hQc_hit:∀ S∈Q_c,(S∩A_min).Nonempty:=fun S hS =>
   Qe hF (Ze _ (Ze _ hS))
    (Zg _ hAmin) (fun h=>(hPnc A_min hAmin).2.2 (h ▸ (hQc S hS).2))
  have hQbd:=Q6 N c hN1 hc Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit
  rw[hAmin_card] at hQbd
  have hPN_sub:Zt N (P_c∪P_nc) :=Qd hF (Zu
    (Zs.trans Zr) Zs)
  have hPbd:=X9 N hN1 (P_c∪P_nc) hPN_sub (fun A hA=>by
   rcases Zd.mp hA with h|h
   ·exact⟨(hPc A h).1,(hPc A h).2.1⟩
   ·exact⟨(hPnc A h).1,(hPnc A h).2.1⟩)
  rw[Zq hdisjPN,Nat.cast_add] at hPbd
  have hm_ub:(m_nat:ℝ)≤(85/1000:ℝ)*(N:ℝ):=by
   have h1:1000*m_nat≤85*N:=by omega
   have h1R:1000*(m_nat:ℝ)≤85*(N:ℝ):=by exact_mod_cast h1
   linarith
  have hQmain:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2≤(85/1000:ℝ)*(N:ℝ)^2:=by nlinarith[sq_nonneg (m_nat:ℝ)]
  have herr:12*(N:ℝ)*(log (N:ℝ)+2)≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,hLsq]
  have hmain:(85/1000:ℝ)*(N:ℝ)^2+(4125/10000:ℝ)*(N:ℝ)^2≤(N:ℝ)^2/2:=by nlinarith
  linarith only[hQbd,hPbd,hQmain,herr,hmain]
 have hm_ge_nat:N/12+2≤ m_nat:=by omega
 set P1_nc:=P_nc.filter (fun A=>apStep A=1)
 set c':=N+1-c
 have hc':c'∈Icc 1 N:=by
  have:=Zb.mp hc;exact Zb.mpr ⟨by omega,by omega⟩
 have hR_eq:Ql N (Q_c∪P_c∪P_nc) =Ql N Q_c∪Ql N P_c∪Ql N P_nc:=by simp only[Ql,image_union]
 rcases P1_nc.eq_empty_or_nonempty with hP1_empty|hP1_ne
 swap
 ·have hP1_one:∀ A∈P1_nc,A⊆Icc 1 (c-1)\/A⊆Icc (c+1) N:=fun A hA=>by
   obtain⟨hAP,hst⟩:=Za.mp hA
   exact Wj (hsubN A hAP) (hPnc A hAP).1 (hPnc A hAP).2.1 (hPnc A hAP).2.2
    (by rw[hst];intro x _;simp only[Nat.mod_one])
  have hP1_nonempty_elem:∀ A∈P1_nc,A.Nonempty:=fun A hA =>
   card_pos.mp (by have:=(hPnc A (Za.mp hA).1).2.1;omega)
  rcases Wu
    (Qd hF ((Zl _ _).trans Zs))
    hP1_nonempty_elem hP1_one with hL|hR
  ·exact Xb N c m_nat hN hc hm_ge_nat Q_c P_c P_nc A_min
    hF hdisjQP hdisjQN hdisjPN hQc hPc
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,(hPnc A hA).2.2,hm_le A hA⟩)
    hAmin hAmin_card hP1_ne hL
  ·
   have hF':Zt N (Ql N Q_c∪Ql N P_c∪Ql N P_nc):=by rw[←hR_eq];exact W1 hF
   have hbd':=Xb N c' m_nat hN hc' hm_ge_nat
    (Ql N Q_c) (Ql N P_c) (Ql N P_nc) (Qm N A_min)
    hF' (Q3 hsubQ hsubP hdisjQP)
    (Q3 hsubQ hsubN hdisjQN) (Q3 hsubP hsubN hdisjPN)
    (fun S' hS'=>by
     obtain⟨S,hS,rfl⟩:=Zi.mp hS';exact⟨mt (Q8 (hsubQ S hS)).mp (hQc S hS).1,(Q5 (hsubQ S hS) hc).mpr (hQc S hS).2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubP A hA)).mpr (hPc A hA).1,
      by rw[Q9 (hsubP A hA)];exact (hPc A hA).2.1,
      (Q5 (hsubP A hA) hc).mpr (hPc A hA).2.2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubN A hA)).mpr (hPnc A hA).1,
      by rw[Q9 (hsubN A hA)];exact (hPnc A hA).2.1,
      mt (Q5 (hsubN A hA) hc).mp (hPnc A hA).2.2,
      by rw[Q9 (hsubN A hA)];exact hm_le A hA⟩)
    (Zi.mpr ⟨A_min,hAmin,rfl⟩)
    (by rw[Q9 (hsubN A_min hAmin)];exact hAmin_card)
    (by
     obtain⟨A,hA⟩:=hP1_ne;obtain⟨hAP,hst⟩:=Za.mp hA
     refine⟨Qm N A,Za.mpr ⟨Zi.mpr ⟨A,hAP,rfl⟩,?_⟩⟩
     rw[Xe (hsubN A hAP) (hPnc A hAP).1 (hPnc A hAP).2.1,hst])
    (fun A' hA'=>by
     obtain⟨hA'm,hst'⟩:=Za.mp hA';obtain⟨A,hA,rfl⟩:=Zi.mp hA'm;rw[Xe (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1] at hst';exact Xg hc (hR A (Za.mpr ⟨hA,hst'⟩)))
   rw[Wi hsubQ,Wi hsubP,Wi hsubN] at hbd';exact hbd'
 have hPnc_ge2:∀ A∈P_nc,2≤ apStep A:=fun A hA=>by
  have h1:=(Qg (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1).1
  have hne1:apStep A≠1:=fun h=>by
   have:A∈P1_nc:=Za.mpr ⟨hA,h⟩
   rw[hP1_empty] at this;exact Finset.notMem_empty A this
  omega
 set m:ℝ:=(m_nat:ℝ)/(N:ℝ)
 by_cases hm19:m≤19/100
 ·
  set P1_c:=P_c.filter (fun A=>apStep A=1)
  set P2_c:=P_c.filter (fun A=>2≤ apStep A)
  have hPc_part:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by
   have hd:Disjoint P1_c P2_c:=by
    rw[Zk];intro A h1 h2
    have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
   have hu:P_c=P1_c∪P2_c:=by
    ext A;simp only[P1_c,P2_c,Zd,Za]
    constructor
    ·intro hA
     have h1:=(Qg (hsubP A hA) (hPc A hA).1 (hPc A hA).2.1).1
     rcases Nat.eq_or_lt_of_le h1 with h|h
     ·exact Or.inl ⟨hA,h.symm⟩
     ·exact Or.inr ⟨hA,h⟩
    ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
   rw[hu,Zq hd,Nat.cast_add]
  have hP1Q_sub:Zt N (P1_c∪Q_c) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    (Zr.trans Zr))
  have hP1Q_disj:Disjoint P1_c Q_c :=Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm
  have hAmin_erase:A_min⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc A_min hAmin).2.2 (h ▸ hx),hsubN A_min hAmin hx⟩
  have hQc_hit:∀ S∈Q_c,(S∩A_min).Nonempty:=fun S hS =>
   Qe hF (Ze _ (Ze _ hS))
    (Zg _ hAmin) (fun h=>(hPnc A_min hAmin).2.2 (h ▸ (hQc S hS).2))
  have ham:=Xn N c hN1 hc P1_c Q_c A_min hP1Q_sub hP1Q_disj
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
   hQc hAmin_erase
  have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
  have hnh:=Qw N c hN1 Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit
  have hQs:(Q_c.card:ℝ)=((Qa c A_min Q_c).card:ℝ) +((Q_c \ Qa c A_min Q_c).card:ℝ):=by
   have:=Yb (Qx c A_min Q_c)
   exact_mod_cast (by omega:Q_c.card=(Qa c A_min Q_c).card+(Q_c \ Qa c A_min Q_c).card)
  rw[hAmin_card] at ham;have hP2N_disj:Disjoint P2_c P_nc :=Finset.disjoint_of_subset_left (Zl _ _) hdisjPN
  have hP2N_sub:Zt N (P2_c∪P_nc) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    Zs)
  have hP2N:=Wz N hN1 (P2_c∪P_nc) hP2N_sub (fun A hA=>by
   rcases Zd.mp hA with h1|h2
   ·obtain⟨hA',hst⟩:=Za.mp h1;exact⟨(hPc A hA').1,(hPc A hA').2.1,hst⟩
   ·exact⟨(hPnc A h2).1,(hPnc A h2).2.1,hPnc_ge2 A h2⟩)
  rw[Zq hP2N_disj,Nat.cast_add] at hP2N
  have heq:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2+((N:ℝ)-(m_nat:ℝ))^2/4 =((m-m^2/2)+(1-m)^2/4)*(N:ℝ)^2:=by dsimp only[m];field_simp
  have hineq:=Vx (by positivity) hm19
  have hmain:((m-m^2/2)+(1-m)^2/4+129/800)*(N:ℝ)^2≤(N:ℝ)^2/2:=by
   calc _≤(1/2)*(N:ℝ)^2:=Zo hineq (sq_nonneg _)
     _=(N:ℝ)^2/2:=by ring
  have herr:2*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,hLsq,h1sq]
  linarith only[hPc_part,ham,hnh,hQs,hP2N,heq,hmain,herr]
 push Not at hm19
 have h19_nat:19*N<100*m_nat:=by
  have:(19:ℝ)*(N:ℝ)<100*(m_nat:ℝ):=by
   have:=(lt_div_iff₀ hNpos).mp (show (19/100:ℝ)<(m_nat:ℝ)/(N:ℝ) from hm19)
   linarith
  exact_mod_cast this
 have hPnc_Icc5:∀ A∈P_nc,apStep A∈Icc 2 5:=fun A hA =>
  Zb.mpr ⟨hPnc_ge2 A hA,Xp (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1 (hm_le A hA) (by omega)⟩
 have hPnc_19:∀ A∈P_nc,(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ):=fun A hA=>by
  have h1:(m_nat:ℝ)≤(A.card:ℝ):=by exact_mod_cast hm_le A hA
  have h2:(19/100:ℝ)*(N:ℝ)<(m_nat:ℝ):=(lt_div_iff₀ hNpos).mp hm19;linarith
 have hPnc_full_prop:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A ∧
   apStep A∈Icc 2 5/\(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ):=fun A hA =>
  ⟨(hPnc A hA).1,(hPnc A hA).2.1,(hPnc A hA).2.2,hPnc_Icc5 A hA,hPnc_19 A hA⟩
 have hCaseA_side:∀ B∈P_nc,B⊆Icc 1 (c-1)\/B⊆Icc (c+1) N →
   (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(N:ℝ)^2/2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  intro B hB hside
  rcases hside with hBL|hBR
  ·exact Xc N c hN hc Q_c P_c P_nc B hF hdisjQP hdisjQN hdisjPN
    hQc hPc hPnc_full_prop hB hBL
  ·have hF':Zt N (Ql N Q_c∪Ql N P_c∪Ql N P_nc):=by
    rw[←hR_eq];exact W1 hF
   have hbd':=Xc N c' hN hc'
    (Ql N Q_c) (Ql N P_c) (Ql N P_nc) (Qm N B)
    hF' (Q3 hsubQ hsubP hdisjQP)
    (Q3 hsubQ hsubN hdisjQN) (Q3 hsubP hsubN hdisjPN)
    (fun S' hS'=>by
     obtain⟨S,hS,rfl⟩:=Zi.mp hS';exact⟨mt (Q8 (hsubQ S hS)).mp (hQc S hS).1,(Q5 (hsubQ S hS) hc).mpr (hQc S hS).2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubP A hA)).mpr (hPc A hA).1,
      by rw[Q9 (hsubP A hA)];exact (hPc A hA).2.1,
      (Q5 (hsubP A hA) hc).mpr (hPc A hA).2.2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubN A hA)).mpr (hPnc A hA).1,
      by rw[Q9 (hsubN A hA)];exact (hPnc A hA).2.1,
      mt (Q5 (hsubN A hA) hc).mp (hPnc A hA).2.2,
      by rw[Xe (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1];exact hPnc_Icc5 A hA,
      by rw[Q9 (hsubN A hA)];exact hPnc_19 A hA⟩)
    (Zi.mpr ⟨B,hB,rfl⟩) (Xg hc hBR)
   rw[Wi hsubQ,Wi hsubP,Wi hsubN] at hbd';exact hbd'
 by_cases hmod2:∃ B∈P_nc,apStep B=2/\∀ x∈B,x % 2≠c % 2
 ·obtain⟨B,hB,-,hBm⟩:=hmod2
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc B hB).2.2 (h ▸ hx),hsubN B hB hx⟩
  have hq2:=Wv N c 2 hN1 hc le_rfl P_c Q_c B hPQ_sub hdisjQP.symm hPc hQc
   hB_erase hBm
   (fun A hA=>Qe hF (Ze _ (Zg _ hA))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hPc A hA).2.2)))
   (fun S hS=>Qe hF (Ze _ (Ze _ hS))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hQc S hS).2)))
  have hPnc_bd:(P_nc.card:ℝ)≤(57/1000:ℝ)*(N:ℝ)^2+32*(N:ℝ):=by
   have hraw:=Wg N 2 5 m_nat hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm_le A hA,hPnc_Icc5 A hA⟩)
   have hsum_le:∑ d∈Icc (2:ℕ) 5,fInt (1/(d:ℝ)) m≤57/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm19.le (by positivity)).trans Vp
   have h4:((5+1-2:ℕ):ℝ)=4:=by norm_num
   rw[h4] at hraw;dsimp only[m] at hsum_le;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only[hraw,hmul]
  have hmain:(1/2-1/(2*((2:ℕ):ℝ)^2)+57/1000)*(N:ℝ)^2≤(N:ℝ)^2/2:=by norm_num;nlinarith only[sq_nonneg (N:ℝ)]
  have herr:210*(N:ℝ)*(log (N:ℝ)+2)^2+32*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,h1sq]
  linarith only[hq2,hPnc_bd,hmain,herr]
 by_cases hst2:∃ B∈P_nc,apStep B=2
 ·obtain⟨B,hB,hB2⟩:=hst2
  have hBm:∀ x∈B,x % apStep B=c % apStep B:=by
   rw[hB2];intro x hx;by_contra hne
   have hall:∀ z∈B,z % 2≠c % 2:=fun z hz=>by
    have:=Xi (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 z hz x hx
    rw[hB2] at this;omega
   exact hmod2 ⟨B,hB,hB2,hall⟩
  exact hCaseA_side B hB (Wj (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 (hPnc B hB).2.2 hBm)
 have hPnc_Icc35:∀ A∈P_nc,apStep A∈Icc 3 5:=fun A hA=>by
  have h:=Zb.mp (hPnc_Icc5 A hA)
  have hne2:apStep A≠2:=fun h2=>hst2 ⟨A,hA,h2⟩
  exact Zb.mpr ⟨by omega,h.2⟩
 obtain⟨B,hB⟩:=hPnc_ne;set d₀:=apStep B;have hd₀35:=Zb.mp (hPnc_Icc35 B hB)
 by_cases hBm:∀ x∈B,x % d₀=c % d₀
 ·exact hCaseA_side B hB (Wj (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 (hPnc B hB).2.2 hBm)
 ·push Not at hBm
  obtain⟨x₀,hx₀,hx₀ne⟩:=hBm
  have hBne:∀ x∈B,x % d₀≠c % d₀:=fun x hx=>by
   have:=Xi (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 x hx x₀ hx₀
   exact fun h=>hx₀ne (this.symm.trans h)
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc B hB).2.2 (h ▸ hx),hsubN B hB hx⟩
  have hqd:=Wv N c d₀ hN1 hc (by omega) P_c Q_c B hPQ_sub hdisjQP.symm hPc hQc
   hB_erase hBne
   (fun A hA=>Qe hF (Ze _ (Zg _ hA))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hPc A hA).2.2)))
   (fun S hS=>Qe hF (Ze _ (Ze _ hS))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hQc S hS).2)))
  have hPnc_bd:(P_nc.card:ℝ)≤(13/1000:ℝ)*(N:ℝ)^2+24*(N:ℝ):=by
   have hraw:=Wg N 3 5 m_nat hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm_le A hA,hPnc_Icc35 A hA⟩)
   have hsum_le:∑ d∈Icc (3:ℕ) 5,fInt (1/(d:ℝ)) m≤13/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm19.le (by positivity)).trans Kg
   have h3:((5+1-3:ℕ):ℝ)=3:=by norm_num
   rw[h3] at hraw;dsimp only[m] at hsum_le;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only[hraw,hmul]
  have hinv:(20/1000:ℝ)≤1/(2*(d₀:ℝ)^2):=by
   have hd5:(d₀:ℝ)≤5:=by exact_mod_cast hd₀35.2
   have hd0pos:(0:ℝ)<(d₀:ℝ):=by exact_mod_cast (by omega:0< d₀)
   have hpos:(0:ℝ)<2*(d₀:ℝ)^2:=by positivity
   rw[le_div_iff₀ hpos];nlinarith only[hd5,hd0pos]
  have hmain:(1/2-1/(2*(d₀:ℝ)^2)+13/1000)*(N:ℝ)^2≤(N:ℝ)^2/2:=by nlinarith only[hinv,sq_nonneg (N:ℝ)]
  have herr:210*(N:ℝ)*(log (N:ℝ)+2)^2+24*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,h1sq]
  linarith only[hqd,hPnc_bd,hmain,herr]

end Szabo272
