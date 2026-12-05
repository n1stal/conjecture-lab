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
public import Szabo272LicensedPart30

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma V3 (N c m_nat:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N) (mod2:Bool)
  (F:Zf (Zf ℕ)) (hF:Zt N F)
  (hAP:∀ A∈F,IsAP A/\2≤ A.card/\c∉A/\m_nat≤ A.card/\apStep A=2)
  (hmod:mod2=false->∀ A∈F,∀ x∈A,x % 2=c % 2) :
  let y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
  (F.card:ℝ) ≤ fInt (if mod2 then 1/2 else max (1-y) y/2) ((m_nat:ℝ)/(N:ℝ))*(N:ℝ)^2+8*(N:ℝ):=by
 intro y
 have hsub:∀ A∈F,A⊆Icc 1 N:=fun A hA=>Zy.mp (hF.1 hA)
 have hstep2:∀ A∈F,∃ x₀ k,2≤ k/\m_nat≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*2:=by
  intro A hA;obtain⟨-,-,x₀,k,hk2,hcard,hX⟩:=Qg (hsub A hA) (hAP A hA).1 (hAP A hA).2.1;rw[(hAP A hA).2.2.2.2] at hX
  exact⟨x₀,k,hk2,by rw[←hcard];exact (hAP A hA).2.2.2.1,hX⟩
 have hmeet:∀ A∈F,∀ B∈F,A≠B->(A∩B).Nonempty:=fun _ hA _ hB hAB=>Qe hF hA hB hAB
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2
 have h1my:1-y=(c:ℝ)/(N:ℝ):=by dsimp only[y];rw[Nat.cast_sub hcN];field_simp;ring
 cases mod2
 ·simp only[Bool.false_eq_true,↓reduceIte]
  have hmod_all:=hmod rfl
  have hone:∀ A∈F,A⊆Icc 1 (c-1)\/A⊆Icc (c+1) N:=fun A hA =>
   Wj (hsub A hA) (hAP A hA).1 (hAP A hA).2.1 (hAP A hA).2.2.1
    (by rw[(hAP A hA).2.2.2.2];exact hmod_all A hA)
  have hne:∀ A∈F,A.Nonempty:=fun A hA=>card_pos.mp (by have:=(hAP A hA).2.1;omega)
  have hL1:max (1-y) y≤1:=by
   refine max_le ?_ ?_
   ·rw[h1my,div_le_one hNpos];exact_mod_cast hcN
   ·dsimp only[y];rw[div_le_one hNpos];exact_mod_cast Nat.sub_le N c
  rcases Wu hF hne hone with hL|hR
  ·have hba:1≤ c-1->(((c-1)-1:ℕ):ℝ)≤ max (1-y) y*(N:ℝ):=by
    intro _
    have h1:(((c-1)-1:ℕ):ℝ)≤(c:ℝ):=by exact_mod_cast (by omega:c-1-1≤ c)
    have h2:(c:ℝ)=(1-y)*(N:ℝ):=by rw[h1my,div_mul_cancel₀ _ hNpos.ne']
    have h3:(1-y)*(N:ℝ)≤ max (1-y) y*(N:ℝ) :=Zo (Ym _ _) hNpos.le;linarith
   simpa only [Nat.cast_ofNat] using
    Qy N 1 (c-1) 2 m_nat hN (by omega) hL1 hba F hL hstep2 hmeet
  ·have hba:c+1≤ N->((N-(c+1):ℕ):ℝ)≤ max (1-y) y*(N:ℝ):=by
    intro _
    have h1:((N-(c+1):ℕ):ℝ)≤((N-c:ℕ):ℝ):=by exact_mod_cast (by omega:N-(c+1)≤ N-c)
    have h2:((N-c:ℕ):ℝ)=y*(N:ℝ):=by dsimp only[y];rw[div_mul_cancel₀ _ hNpos.ne']
    have h3:y*(N:ℝ)≤ max (1-y) y*(N:ℝ) :=Zo (Yn _ _) hNpos.le;linarith
   simpa only [Nat.cast_ofNat] using
    Qy N (c+1) N 2 m_nat hN (by omega) hL1 hba F hR hstep2 hmeet
 ·simp only[↓reduceIte]
  simpa only [Nat.cast_ofNat] using
   Qy N 1 N 2 m_nat hN (by omega) le_rfl
    (fun _=>by rw[one_mul];exact_mod_cast Nat.sub_le N 1) F hsub hstep2 hmeet
lemma Xc (N c:ℕ) (hN:1000≤ N) (hc:c∈Icc 1 N)
  (Q_c P_c P_nc:Zf (Zf ℕ)) (B:Zf ℕ)
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjQP:Disjoint Q_c P_c) (_hdisjQN:Disjoint Q_c P_nc) (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPnc:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A ∧
   apStep A∈Icc 2 5/\(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ))
  (hB:B∈P_nc) (hBL:B⊆Icc 1 (c-1)) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(N:ℝ)^2/2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤ log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only[hlog2_ge]
 have h1sq:(1:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith only[hlog2_ge]
 have hsubB:B⊆Icc 1 N:=Zy.mp (hF.1 (Zg _ hB));have hBspec:=hPnc B hB;set d₀:=apStep B;obtain⟨hd₀1,-,L_s,m_b,hmb2,hBcard,hBseq⟩:=Qg hsubB hBspec.1 hBspec.2.1;have hd₀_Icc:d₀∈Icc 2 5:=hBspec.2.2.2.1
 have hL1:1≤ L_s:=(Zb.mp (hBL ((hBseq L_s).mpr ⟨0,by omega,by simp⟩))).1
 have hR_le:L_s+(m_b-1)*d₀≤ c-1 :=(Zb.mp (hBL ((hBseq _).mpr ⟨m_b-1,by omega,rfl⟩))).2
 have hRc:L_s+(m_b-1)*d₀< c:=by omega
 set R_s:=L_s+(m_b-1)*d₀
 set P1_c:=P_c.filter (fun A=>apStep A=1)
 set P2_c:=P_c.filter (fun A=>2≤ apStep A)
 have hPc_part:P_c.card=P1_c.card+P2_c.card:=by
  have hdisj:Disjoint P1_c P2_c:=by
   rw[Zk];intro A h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
  rw[←Zq hdisj];congr 1;ext A;simp only[P1_c,P2_c,Zd,Za]
  constructor
  ·intro hA
   have h1:=(Qg (Zy.mp (hF.1 (Ze _ (Zg _ hA))))
    (hPc A hA).1 (hPc A hA).2.1).1
   rcases Nat.eq_or_lt_of_le h1 with h|h
   ·exact Or.inl ⟨hA,h.symm⟩
   ·exact Or.inr ⟨hA,h⟩
  ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
 have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
  Zw.mpr ⟨fun h=>hBspec.2.2.1 (h ▸ hx),hsubB hx⟩
 have hQc_hit:∀ S∈Q_c,(S∩B).Nonempty:=fun S hS =>
  Qe hF (Ze _ (Ze _ hS)) (Zg _ hB)
   (fun h=>hBspec.2.2.1 (h ▸ (hQc S hS).2))
 have hPc_hit:∀ A∈P_c,(A∩B).Nonempty:=fun A hA =>
  Qe hF (Ze _ (Zg _ hA)) (Zg _ hB)
   (fun h=>hBspec.2.2.1 (h ▸ (hPc A hA).2.2))
 have hQ_sub:Zt N Q_c :=Qd hF ((Zr).trans Zr)
 have hP1Q_sub:Zt N (P1_c∪Q_c):=by
  refine Qd hF (Zu ?_ ?_)
  ·exact ((Zl _ _).trans Zs).trans Zr
  ·exact Zr.trans Zr
 have hP1Q_disj:Disjoint P1_c Q_c :=(Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm)
 have hstep_bd:=Xd N c L_s d₀ m_b hN1 hc hd₀1 (by omega) hL1 hRc B hBseq
  P1_c Q_c hP1Q_sub hP1Q_disj
  (fun A hA=>by
   obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
  (fun A hA=>hPc_hit A (Za.mp hA).1) hQc
 have hnonhit:=Qw N c hN1 Q_c B hQ_sub (fun S hS=>(hQc S hS).1)
  (fun S hS=>(hQc S hS).2) hB_erase hQc_hit
 have hQ_split:(Q_c.card:ℝ)=((Qa c B Q_c).card:ℝ)+((Q_c \ Qa c B Q_c).card:ℝ):=by
  have:=Yb (Qx c B Q_c)
  exact_mod_cast (by omega:Q_c.card=(Qa c B Q_c).card+(Q_c \ Qa c B Q_c).card)
 set mb:ℝ:=(m_b:ℝ)/(N:ℝ);set g:ℝ:=((c-R_s:ℕ):ℝ)/(N:ℝ);set y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
 set core:ℝ:=max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2))
           (y-y^2-g*y)
 have hQP1:(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤ core*(N:ℝ)^2+12*(d₀:ℝ)*(N:ℝ)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by dsimp only[core,mb,g,y,R_s] at hstep_bd ⊢;linarith
 have hmb_ge:19/100≤ mb:=by dsimp only[mb];rw[le_div_iff₀ hNpos,←hBcard];exact hBspec.2.2.2.2
 have hy_nn:0≤ y:=by positivity
 have hg_nn:0≤ g:=by positivity
 have hpack_nat:d₀*m_b+(N-c)≤ N+d₀-2:=by
  have hmul:(m_b-1)*d₀+d₀=m_b*d₀:=by
   have:(m_b-1+1)*d₀=(m_b-1)*d₀+d₀:=by rw[Nat.add_mul,one_mul]
   rw[Nat.sub_add_cancel (by omega:1≤ m_b)] at this;exact this.symm
  have:d₀*m_b=m_b*d₀:=Nat.mul_comm d₀ m_b
  have hd2:=(Zb.mp hd₀_Icc).1;omega
 have hpack:(d₀:ℝ)*mb+y≤ if d₀=2 then 1 else 101/100:=by
  split_ifs with hd2
  ·rw[hd2] at hpack_nat ⊢
   have hle:(2*m_b+(N-c):ℕ)≤ N:=by omega
   have hleR:2*(m_b:ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast hle
   dsimp only[mb,y];rw[Nat.cast_ofNat]
   have:(2:ℝ)*((m_b:ℝ)/(N:ℝ))+((N-c:ℕ):ℝ)/(N:ℝ) =(2*(m_b:ℝ)+((N-c:ℕ):ℝ))/(N:ℝ):=by ring
   rw[this,div_le_one hNpos];exact hleR
  ·have hd5:=(Zb.mp hd₀_Icc).2
   have hle:d₀*m_b+(N-c)≤ N+3:=by omega
   have hleR:(d₀:ℝ)*(m_b:ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ)+3:=by exact_mod_cast hle
   have hN1000:(1000:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   dsimp only[mb,y]
   have:(d₀:ℝ)*((m_b:ℝ)/(N:ℝ))+((N-c:ℕ):ℝ)/(N:ℝ) =((d₀:ℝ)*(m_b:ℝ)+((N-c:ℕ):ℝ))/(N:ℝ):=by ring
   rw[this,div_le_iff₀ hNpos];linarith
 have hd0_le5:(d₀:ℝ)≤5:=by exact_mod_cast (Zb.mp hd₀_Icc).2
 rcases Vw d₀ hd₀_Icc hmb_ge hy_nn hg_nn hpack with hineq|⟨-,hineq⟩
 ·have hP2N_disj:Disjoint P2_c P_nc :=Finset.disjoint_of_subset_left (Zl _ _) hdisjPN
  have hP2N_sub:Zt N (P2_c∪P_nc) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    Zs)
  have hP2N_bd:=Wz N hN1 (P2_c∪P_nc) hP2N_sub (fun A hA=>by
   rcases Zd.mp hA with h1|h2
   ·obtain⟨hA',hst⟩:=Za.mp h1
    exact⟨(hPc A hA').1,(hPc A hA').2.1,hst⟩
   ·exact⟨(hPnc A h2).1,(hPnc A h2).2.1,(Zb.mp (hPnc A h2).2.2.2.1).1⟩)
  rw[Zq hP2N_disj,Nat.cast_add] at hP2N_bd
  have hPcR:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by exact_mod_cast hPc_part
  have herr:12*(d₀:ℝ)*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,hd0_le5,hLsq,h1sq]
  have hmain:(core+129/800)*(N:ℝ)^2≤(N:ℝ)^2/2:=by
   calc (core+129/800)*(N:ℝ)^2≤(1/2)*(N:ℝ)^2 :=
         Zo hineq (sq_nonneg _)
     _=(N:ℝ)^2/2:=by ring
  linarith only[hPcR,hQP1,hP2N_bd,herr,hmain]
 ·have hPc_left:∀ A∈P_c,∃ z∈A,z≤ R_s:=fun A hA=>by
   obtain⟨z,hz⟩:=hPc_hit A hA;obtain⟨i,hi,rfl⟩:=(hBseq z).mp (Zn.mp hz).2
   have hmul:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
   exact⟨L_s+i*d₀,(Zn.mp hz).1,by dsimp only[R_s];omega⟩
  have hP2c_bd:=(Xh N c R_s hN1 hc hRc P_c
   (fun A hA=>Zy.mp (hF.1 (Ze _ (Zg _ hA))))
   hPc hPc_left).2.1
  have hP2c_y:(P2_c.card:ℝ)≤(645/1000:ℝ)*(1-y)*y*(N:ℝ)^2 +4*(N:ℝ)*(log (N:ℝ)+2):=by
   have hRc_le:(R_s:ℝ)≤(c:ℝ):=by exact_mod_cast (by omega:R_s≤ c)
   have h1my:(1-y)*y*(N:ℝ)^2=(c:ℝ)*((N-c:ℕ):ℝ):=by dsimp only[y];rw[Nat.cast_sub hcN];field_simp;ring
   have hprod:(R_s:ℝ)*((N-c:ℕ):ℝ)≤(c:ℝ)*((N-c:ℕ):ℝ) :=Zo hRc_le (by positivity)
   linarith only[hP2c_bd,h1my,hprod]
  have hPnc_bd:(P_nc.card:ℝ)≤(57/1000:ℝ)*(N:ℝ)^2+32*(N:ℝ):=by
   set m0:=Nat.ceil ((19/100:ℝ)*(N:ℝ))
   have hm0_le:∀ A∈P_nc,m0≤ A.card:=fun A hA=>Nat.ceil_le.mpr (hPnc A hA).2.2.2.2
   have hraw:=Wg N 2 5 m0 hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm0_le A hA,(hPnc A hA).2.2.2.1⟩)
   have hm0_ge:(19/100:ℝ)≤(m0:ℝ)/(N:ℝ):=by rw[le_div_iff₀ hNpos];exact Nat.le_ceil _
   have hsum_le:∑ d∈Icc (2:ℕ) 5,fInt (1/(d:ℝ)) ((m0:ℝ)/(N:ℝ))≤57/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm0_ge (by positivity)).trans Vp
   have hcast4:((5+1-2:ℕ):ℝ)=4:=by norm_num
   rw[hcast4] at hraw;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only[hraw,hmul]
  have hPcR:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by exact_mod_cast hPc_part
  have herr:12*(d₀:ℝ)*(N:ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)+32*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,hd0_le5,hLsq,h1sq]
  have hmain:(core+(645/1000)*(1-y)*y+57/1000)*(N:ℝ)^2≤(N:ℝ)^2/2:=by
   calc (core+(645/1000)*(1-y)*y+57/1000)*(N:ℝ)^2≤(1/2)*(N:ℝ)^2 :=
         Zo hineq (sq_nonneg _)
     _=(N:ℝ)^2/2:=by ring
  linarith only[hPcR,hQP1,hP2c_y,hPnc_bd,herr,hmain]

end Szabo272
