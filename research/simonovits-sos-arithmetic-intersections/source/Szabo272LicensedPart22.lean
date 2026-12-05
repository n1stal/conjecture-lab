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
public import Szabo272LicensedPart21

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma V2 (d₀ N t w y g mb:ℝ) (hd₀:1≤ d₀) (hN:0< N)
  (ht:0≤ t) (hy:0≤ y) (hg:0≤ g) (hw1:w≤1)
  (hw_ge:t/d₀≤ w) (hw_le:w≤ t+1/N) :
  (mb-mb^2/2)+((t-w)*y-w*(g+t)+w^2/2) ≤ max ((mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2)) (y-y^2-g*y)+1/N:=by
 set w0:ℝ:=t/d₀
 have hw0_nn:0≤ w0:=div_nonneg ht (by linarith)
 have hw0_le_t:w0≤ t:=div_le_self ht hd₀
 have hdec:(t-w)*y-w*(g+t)+w^2/2 ≤(t-w0)*y-w0*(g+t)+w0^2/2+1/N:=by
  have h1:((t-w)*y-w*(g+t)+w^2/2)-((t-w0)*y-w0*(g+t)+w0^2/2) =(w-w0)*((w+w0)/2-(y+g+t)):=by ring
  have hhalf:(1/N)/2=1/(2*N):=by ring
  have h2:(w+w0)/2-(y+g+t)≤1/(2*N):=by linarith
  have h3:0≤ w-w0:=by linarith
  have h4:w-w0≤1:=by linarith
  have h5:(w-w0)*((w+w0)/2-(y+g+t))≤1*(1/(2*N)):=by
   nlinarith[show (0:ℝ)≤1/(2*N) by positivity]
  have h6:1/(2*N)≤1/N:=by linarith[show (0:ℝ)≤1/(2*N) by positivity]
  linarith
 have hpeak:(t-w0)*y-w0*(g+t)+w0^2/2 ≤(max 0 ((d₀-1)*y-g))^2/(4*d₀-2):=by
  set A:=max 0 ((d₀-1)*y-g);have hA_ge:(d₀-1)*y-g≤ A:=Yn _ _
  have ht_eq:t=d₀*w0:=by dsimp only[w0];field_simp
  have h1:(t-w0)*y-w0*(g+t)+w0^2/2 =((d₀-1)*y-g)*w0-((2*d₀-1)/2)*w0^2:=by rw[ht_eq];ring
  rw[h1];have h2:((d₀-1)*y-g)*w0≤ A*w0:=Zo hA_ge hw0_nn
  have hring:A^2/(4*d₀-2)-(A*w0-((2*d₀-1)/2)*w0^2) =((2*d₀-1)/2)*(w0-A/(2*d₀-1))^2:=by
   have hne:(2*d₀-1)≠0:=by linarith
   rw[show 4*d₀-2=2*(2*d₀-1) by ring]
   field_simp;ring
  have hnn2:0≤((2*d₀-1)/2)*(w0-A/(2*d₀-1))^2:=by
   have:0≤(2*d₀-1)/2:=by linarith
   positivity
  linarith
 have hmax1:(mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2) ≤ max ((mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2)) (y-y^2-g*y) :=Ym _ _;linarith
lemma V1 (d₀ N t y g mb:ℝ) (hd₀:1≤ d₀) (hN:0< N)
  (hy:0≤ y) (hmb:0≤ mb) (hmb1:mb≤1)
  (ht_ge:d₀*mb-d₀/N≤ t) (ht_le:t≤1-y-g) :
  (mb-mb^2/2)+((t-mb)*y-mb*(g+t)+mb^2/2) ≤ max ((mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2)) (y-y^2-g*y)+d₀/N:=by
 by_cases hym:y≤ mb
 ·set t0:ℝ:=d₀*mb
  have hstep:(t-mb)*y-mb*(g+t)+mb^2/2 ≤(t0-mb)*y-mb*(g+t0)+mb^2/2+d₀/N:=by
   have h1:((t-mb)*y-mb*(g+t)+mb^2/2)-((t0-mb)*y-mb*(g+t0)+mb^2/2) =(t0-t)*(mb-y):=by ring
   have h2:(t0-t)*(mb-y)≤(d₀/N)*1:=by
    nlinarith[show (0:ℝ)≤ d₀/N by positivity]
   linarith
  have hpeak:(t0-mb)*y-mb*(g+t0)+mb^2/2 ≤(max 0 ((d₀-1)*y-g))^2/(4*d₀-2):=by
   set A:=max 0 ((d₀-1)*y-g);have hA_ge:(d₀-1)*y-g≤ A:=Yn _ _
   have h1:(t0-mb)*y-mb*(g+t0)+mb^2/2 =((d₀-1)*y-g)*mb-((2*d₀-1)/2)*mb^2:=by dsimp only[t0];ring
   rw[h1];have h2:((d₀-1)*y-g)*mb≤ A*mb:=Zo hA_ge hmb
   have hring:A^2/(4*d₀-2)-(A*mb-((2*d₀-1)/2)*mb^2) =((2*d₀-1)/2)*(mb-A/(2*d₀-1))^2:=by
    have hne:(2*d₀-1)≠0:=by linarith
    rw[show 4*d₀-2=2*(2*d₀-1) by ring]
    field_simp;ring
   have hnn2:0≤((2*d₀-1)/2)*(mb-A/(2*d₀-1))^2:=by
    have:0≤(2*d₀-1)/2:=by linarith
    positivity
   linarith
  have hmax1:(mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2) ≤ max ((mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2)) (y-y^2-g*y) :=Ym _ _;linarith
 ·have hstep:(mb-mb^2/2)+((t-mb)*y-mb*(g+t)+mb^2/2)≤ y-y^2-g*y:=by
   have h1:((mb-mb^2/2)+((t-mb)*y-mb*(g+t)+mb^2/2))-(y-y^2-g*y) =(t-(1-y-g))*(y-mb):=by ring
   nlinarith
  have hmax2:y-y^2-g*y ≤ max ((mb-mb^2/2)+(max 0 ((d₀-1)*y-g))^2/(4*d₀-2)) (y-y^2-g*y) :=Yn _ _
  have hdN_nn:0≤ d₀/N:=div_nonneg (by linarith) hN.le
  linarith
lemma X2 {U B:Zf ℕ} (hBU:B⊆U) :2*((U.powersetCard 2).filter (fun e=>(e∩B).Nonempty)).card =B.card*(B.card-1)+2*B.card*(U.card-B.card):=by
 classical
 set V:=U \ B
 have hVcard:V.card=U.card-B.card:=by have h0:V.card+B.card=U.card:=Yb hBU;omega
 have hU_ch:(U.powersetCard 2).card =((U.powersetCard 2).filter (fun e=>(e∩B).Nonempty)).card+(V.powersetCard 2).card:=by
  have hcompl:(U.powersetCard 2).filter (fun e=>¬ (e∩B).Nonempty)=V.powersetCard 2:=by
   ext e;simp only[Za,Zz,not_nonempty_iff_eq_empty]
   constructor
   ·rintro⟨⟨heU,he2⟩,hemp⟩
    refine⟨fun z hz=>Ye.mpr ⟨heU hz,fun hzB=>?_⟩,he2⟩
    have:z∈e∩B:=Zn.mpr ⟨hz,hzB⟩
    rw[hemp] at this;exact Finset.notMem_empty z this
   ·rintro⟨heV,he2⟩
    refine⟨⟨heV.trans Finset.sdiff_subset,he2⟩,?_⟩
    rw[eq_empty_iff_forall_notMem];intro z hz;obtain⟨hze,hzB⟩:=Zn.mp hz;exact (Ye.mp (heV hze)).2 hzB
  rw[←hcompl];exact (card_filter_add_card_filter_not _).symm
 rw[card_powersetCard,card_powersetCard,hVcard] at hU_ch
 have h1:2*U.card.choose 2=U.card*(U.card-1):=by rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self U.card).two_dvd]
 have h2:2*(U.card-B.card).choose 2=(U.card-B.card)*(U.card-B.card-1):=by rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
 have hw_le:B.card≤ U.card:=Zm hBU
 have hdiff:U.card*(U.card-1)=(U.card-B.card)*(U.card-B.card-1) +B.card*(B.card-1)+2*B.card*(U.card-B.card):=by
  rcases Nat.eq_zero_or_pos B.card with hw0|hwpos
  ·rw[hw0];simp
  ·rcases eq_or_lt_of_le hw_le with heq|hlt
   ·rw[heq,Nat.sub_self];simp
   ·zify [hw_le,hwpos,(show 1≤ U.card by omega),(show 1≤ U.card-B.card by omega)];ring
 omega
lemma Xd (N c L_s d₀ m_b:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (hd₀:1≤ d₀) (hmb:1≤ m_b) (hL1:1≤ L_s) (hRc:L_s+(m_b-1)*d₀< c)
  (B_s:Zf ℕ) (hBs_eq:∀ x,x∈B_s↔∃ i< m_b,x=L_s+i*d₀)
  (P1_c Q_c:Zf (Zf ℕ))
  (hF:Zt N (P1_c∪Q_c))
  (hdisj:Disjoint P1_c Q_c)
  (hP1:∀ A∈P1_c,IsAP A/\2≤ A.card/\c∈A/\apStep A=1)
  (hP1_hit:∀ A∈P1_c,(A∩B_s).Nonempty)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S) :
  let R_s:=L_s+(m_b-1)*d₀
  let mb:ℝ:=(m_b:ℝ)/(N:ℝ)
  let g:ℝ:=((c-R_s:ℕ):ℝ)/(N:ℝ)
  let y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
  ((Qa c B_s Q_c).card:ℝ)+(P1_c.card:ℝ) ≤ max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2))
     (y-y^2-g*y)*(N:ℝ)^2+12*(d₀:ℝ)*(N:ℝ):=by
 classical
 intro R_s mb g y
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2;have hRs_lt:R_s< c:=hRc
 have hBs_card:B_s.card=m_b:=Qo hmb (fun _=>hd₀) hBs_eq
 have hBs_sub:B_s⊆(Icc 1 N).erase c:=by
  intro x hx;obtain⟨i,hi,rfl⟩:=(hBs_eq x).mp hx
  have:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
  exact Zw.mpr ⟨by omega,Zb.mpr ⟨by omega,by omega⟩⟩
 have hQ_sub:Zt N Q_c :=⟨(Zs (s₁:=P1_c)).trans hF.1,fun S hS T hT hST =>
   hF.2 (Zc.mpr (Zg _ (Zc.mp hS)))
    (Zc.mpr (Zg _ (Zc.mp hT))) hST⟩
 have hIcc:∀ A∈P1_c,∃ L R:ℕ,1≤ L/\L≤ R_s/\c≤ R/\R≤ N/\A=Icc L R:=by
  intro A hA;have hsubA:A⊆Icc 1 N:=Zy.mp (hF.1 (Ze _ hA));obtain⟨u,v,huc,hvN,hAeq⟩:=W0 hsubA (hP1 A hA).1 (hP1 A hA).2.1 (hP1 A hA).2.2.1;rw[(hP1 A hA).2.2.2] at huc hvN hAeq;simp only[mul_one] at huc hvN hAeq
  have hEq:A=Icc (c-u) (c+v):=by
   ext x;rw[hAeq x,Zb]
   constructor
   ·rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩) <;> omega
   ·intro ⟨h1,h2⟩
    rcases le_total x c with hle|hge
    ·left;exact⟨c-x,by omega,by omega⟩
    ·right;exact⟨x-c,by omega,by omega⟩
  obtain⟨z,hz⟩:=hP1_hit A hA;obtain⟨hzA,hzB⟩:=Zn.mp hz;obtain⟨i,hi,rfl⟩:=(hBs_eq z).mp hzB
  have hzR:L_s+i*d₀≤ R_s:=by
   have:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega);dsimp only[R_s];omega
  have hcu:c-u≤ L_s+i*d₀:=(Zb.mp (hEq ▸ hzA)).1
  exact⟨c-u,c+v,by omega,by omega,by omega,by omega,hEq⟩
 let getL:Zf ℕ->ℕ:=fun A=>if hA:A∈P1_c then (hIcc A hA).choose else 0
 let getR:Zf ℕ->ℕ:=fun A=>if hA:A∈P1_c then (hIcc A hA).choose_spec.choose else 0
 have hLR:∀ A∈P1_c,1≤ getL A/\getL A≤ R_s/\c≤ getR A/\getR A≤ N/\A=Icc (getL A) (getR A):=by intro A hA;simpa only [getL,getR,dif_pos hA] using (hIcc A hA).choose_spec.choose_spec
 have hinj_LR:Set.InjOn (fun A=>(getL A,getR A)) (P1_c:Set (Zf ℕ)):=by intro A hA A' hA' heq;have h1:getL A=getL A':=congrArg Prod.fst heq;have h2:getR A=getR A':=congrArg Prod.snd heq;rw[(hLR A (Zc.mp hA)).2.2.2.2,(hLR A' (Zc.mp hA')).2.2.2.2,h1,h2]
 set P_bdy:=P1_c.filter (fun A=>getR A=c)
 set P_int:=P1_c.filter (fun A=>c< getR A)
 have hP1_split:P1_c.card=P_bdy.card+P_int.card:=by
  have heq:P_int=P1_c.filter (fun A=>¬ (getR A=c)):=by
   refine filter_congr fun A hA=>?_;have:=(hLR A hA).2.2.1;omega
  rw[heq];exact (card_filter_add_card_filter_not _).symm
 have hPbdy_le:P_bdy.card≤ N:=by
  have hmaps:Set.MapsTo (fun A=>(getL A,getR A)) (P_bdy:Set (Zf ℕ))
    (((Icc 1 N) ×ˢ {c}:Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAP,hRc'⟩:=Za.mp (Zc.mp hA);obtain⟨h1,hLR',-,-,-⟩:=hLR A hAP
   exact Zc.mpr (Zh.mpr ⟨Zb.mpr ⟨h1,by omega⟩,Zj.mpr hRc'⟩)
  exact (card_le_card_of_injOn _ hmaps (hinj_LR.mono (Finset.coe_subset.mpr (Zl _ _)))).trans
   (by simp[Nat.card_Icc])
 rcases P_int.eq_empty_or_nonempty with hPint0|hPint_ne
 ·have hhit:=Qq (P:=B_s) hQ_sub (fun S hS=>(hQc S hS).2)
   (Forbid:=∅) (Finset.empty_subset _) (fun _ _=>Finset.disjoint_empty_right _)
  simp only[card_empty,add_zero] at hhit
  have hhitR:((Qa c B_s Q_c).card:ℝ)≤(mb-mb^2/2)*(N:ℝ)^2:=by
   have h1:=(by exact_mod_cast hhit:((Qa c B_s Q_c).card:ℝ)≤((Qj N c B_s).card:ℝ)).trans
    (Wc N c hc B_s hBs_sub)
   rw[hBs_card] at h1
   have h2:(m_b:ℝ)*(N:ℝ)-(m_b:ℝ)^2/2=(mb-mb^2/2)*(N:ℝ)^2:=by dsimp only[mb];field_simp
   linarith
  have hP1R:(P1_c.card:ℝ)≤(N:ℝ):=by rw[hP1_split,hPint0,card_empty,add_zero];exact_mod_cast hPbdy_le
  have hnn:(0:ℝ)≤(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2):=by
   have:(1:ℝ)≤(d₀:ℝ):=by exact_mod_cast hd₀
   have:(0:ℝ)<4*(d₀:ℝ)-2:=by linarith
   positivity
  have hmax1:(mb-mb^2/2) ≤ max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2)) (y-y^2-g*y) :=le_trans (by linarith) (Ym _ _)
  have hd₀1:(1:ℝ)≤(d₀:ℝ):=by exact_mod_cast hd₀
  nlinarith[sq_nonneg (N:ℝ)]
 obtain⟨A_L,hAL_mem,hAL_min⟩:=exists_min_image P_int getL hPint_ne;have hAL_P1:=(Za.mp hAL_mem).1;obtain⟨hl1,hlR,-,-,hAL_eq⟩:=hLR A_L hAL_P1;set l_min:=getL A_L
 set B_cov:=B_s.filter (fun x=>l_min≤ x)
 set P_hit:=P_int.filter (fun A=>getL A∈B_cov)
 set P_free:=P_int.filter (fun A=>getL A∉B_cov)
 have hPint_split:P_int.card=P_hit.card+P_free.card :=(card_filter_add_card_filter_not _).symm
 let F1:=((Icc l_min (c-1)).powersetCard 2).filter (fun e=>(e∩B_cov).Nonempty)
 let F2:=P_hit.image (fun A=>({getL A,getR A}:Zf ℕ))
 have hF1_sub:F1⊆Qj N c B_s:=by
  intro e he;obtain⟨heI,⟨p,hp⟩⟩:=Za.mp he;obtain⟨heSub,he2⟩:=Zz.mp heI;obtain⟨hpe,hpBc⟩:=Zn.mp hp
  refine Za.mpr ⟨Zz.mpr ⟨fun z hz=>?_,he2⟩,⟨p,Zn.mpr ⟨hpe,(Za.mp hpBc).1⟩⟩⟩
  have hzI:=Zb.mp (heSub hz)
  exact Zw.mpr ⟨by omega,Zb.mpr ⟨by omega,by omega⟩⟩
 have hF2_sub:F2⊆Qj N c B_s:=by
  intro e he;obtain⟨A,hA,rfl⟩:=Zi.mp he;obtain⟨hAint,hLBc⟩:=Za.mp hA;obtain⟨hAP1,hcRA⟩:=Za.mp hAint;obtain⟨h1,hLR',-,hRN,-⟩:=hLR A hAP1
  refine Za.mpr ⟨Zz.mpr ⟨fun z hz=>?_,?_⟩,⟨getL A,Zn.mpr ⟨by simp,(Za.mp hLBc).1⟩⟩⟩
  ·simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl <;> exact Zw.mpr ⟨by omega,Zb.mpr ⟨by omega,by omega⟩⟩
  ·rw[card_insert_of_notMem (Finset.notMem_singleton.mpr (by omega)),card_singleton]
 have hF12_disj:Disjoint F1 F2:=by
  rw[Zk];intro e h1 h2;obtain⟨A,hA,rfl⟩:=Zi.mp h2;have hcRA:=(Za.mp (Za.mp hA).1).2;have hsub:=(Zz.mp (Za.mp h1).1).1
  have hRA_le:=(Zb.mp (hsub (by simp:getR A∈({getL A,getR A}:Zf ℕ)))).2
  omega
 have hF_disj_Q:∀ S∈Q_c,Disjoint (Qs c S) (F1∪F2):=by
  intro S hSQ;rw[Zk];intro e heS heU
  rcases Zd.mp heU with he1|he2
  ·have hsubI:=(Zz.mp (Za.mp he1).1).1
   have hsubAL:e⊆A_L:=by
    intro z hz;have hzI:=Zb.mp (hsubI hz);rw[hAL_eq,Zb]
    have:=(hLR A_L hAL_P1).2.2.1;exact⟨hzI.1,by omega⟩
   have hSA:S≠A_L:=fun h=>Zk.mp hdisj hAL_P1 (h ▸ hSQ)
   exact Qt hF (Zg _ hSQ) (Ze _ hAL_P1)
    hSA (hP1 A_L hAL_P1).2.2.1 heS hsubAL
  ·obtain⟨A,hA,rfl⟩:=Zi.mp he2
   have hAP1:=(Za.mp (Za.mp hA).1).1
   have hsubA:({getL A,getR A}:Zf ℕ)⊆A:=by
    obtain⟨_,hLR',hcR,_,hAeq⟩:=hLR A hAP1;intro z hz;simp only[Zx,Zj] at hz
    rw[hAeq,Zb];rcases hz with rfl|rfl <;> omega
   have hSA:S≠A:=fun h=>Zk.mp hdisj hAP1 (h ▸ hSQ)
   exact Qt hF (Zg _ hSQ) (Ze _ hAP1)
    hSA (hP1 A hAP1).2.2.1 heS hsubA
 have hF2_card:F2.card=P_hit.card:=by
  refine card_image_of_injOn fun A hA A' hA' heq=>?_
  obtain⟨hAP1,hcRA⟩:=Za.mp (Za.mp (Zc.mp hA)).1;obtain⟨hA'P1,hcRA'⟩:=Za.mp (Za.mp (Zc.mp hA')).1;have hLA:=(hLR A hAP1).2.1;have hLA':=(hLR A' hA'P1).2.1
  have hm1:getL A∈({getL A',getR A'}:Zf ℕ):=by rw[←heq];simp
  have hm2:getR A∈({getL A',getR A'}:Zf ℕ):=by rw[←heq];simp
  simp only[Zx,Zj] at hm1 hm2
  have hpair:(getL A,getR A)=(getL A',getR A'):=Prod.ext (by omega) (by omega)
  exact hinj_LR (Zc.mpr hAP1) (Zc.mpr hA'P1) hpair
 set w_nat:=B_cov.card;set span_nat:=c-l_min
 have hBcov_sub:B_cov⊆Icc l_min (c-1):=by
  intro x hx;obtain⟨hxB,hxl⟩:=Za.mp hx;obtain⟨i,hi,rfl⟩:=(hBs_eq x).mp hxB
  have:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
  exact Zb.mpr ⟨hxl,by omega⟩
 have hF1_card:2*F1.card=w_nat*(w_nat-1)+2*w_nat*(span_nat-w_nat):=by
  have h0:=X2 hBcov_sub
  have hUcard:(Icc l_min (c-1)).card=span_nat:=by rw[Nat.card_Icc];omega
  rwa[hUcard] at h0
 have hPfree_le:P_free.card≤(R_s-l_min+1-w_nat)*(N-c):=by
  set Lf:=(Icc l_min R_s) \ B_cov
  have hBcov_subR:B_cov⊆Icc l_min R_s:=by
   intro x hx;obtain⟨hxB,hxl⟩:=Za.mp hx;obtain⟨i,hi,rfl⟩:=(hBs_eq x).mp hxB
   have:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
   exact Zb.mpr ⟨hxl,by dsimp only[R_s];omega⟩
  have hLf_card:Lf.card=R_s-l_min+1-w_nat:=by have h1:Lf.card+w_nat=(Icc l_min R_s).card:=Yb hBcov_subR;rw[Nat.card_Icc] at h1;omega
  have hmaps:Set.MapsTo (fun A=>(getL A,getR A)) (P_free:Set (Zf ℕ))
    ((Lf ×ˢ Icc (c+1) N:Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAint,hLnot⟩:=Za.mp (Zc.mp hA);obtain⟨hAP1,hcRA⟩:=Za.mp hAint;obtain⟨-,hLR',-,hRN,-⟩:=hLR A hAP1;have hl_le:l_min≤ getL A:=hAL_min A hAint
   exact Zc.mpr (Zh.mpr
    ⟨Ye.mpr ⟨Zb.mpr ⟨hl_le,hLR'⟩,hLnot⟩,Zb.mpr ⟨by omega,hRN⟩⟩)
  calc P_free.card≤(Lf ×ˢ Icc (c+1) N).card :=
        card_le_card_of_injOn _ hmaps
          (hinj_LR.mono (Finset.coe_subset.mpr ((Zl _ _).trans (Zl _ _))))
    _=Lf.card*(Icc (c+1) N).card:=card_product _ _
    _=(R_s-l_min+1-w_nat)*(N-c):=by rw[hLf_card,Nat.card_Icc];congr 1;omega
 have hpack:=Qq (P:=B_s) hQ_sub (fun S hS=>(hQc S hS).2)
  (Zu hF1_sub hF2_sub) hF_disj_Q
 rw[Zq hF12_disj,hF2_card] at hpack
 have hhit_R:((Qa c B_s Q_c).card:ℝ)+(F1.card:ℝ)+(P_hit.card:ℝ) ≤(m_b:ℝ)*(N:ℝ)-(m_b:ℝ)^2/2:=by
  have h1:((Qa c B_s Q_c).card:ℝ)+((F1.card+P_hit.card:ℕ):ℝ) ≤((Qj N c B_s).card:ℝ):=by exact_mod_cast hpack
  have h2:=Wc N c hc B_s hBs_sub;rw[hBs_card] at h2;push_cast at h1;linarith
 set t:ℝ:=((R_s-l_min:ℕ):ℝ)/(N:ℝ);set w:ℝ:=(w_nat:ℝ)/(N:ℝ)
 have hw_le_span:w_nat≤ span_nat:=by have h0:=Zm hBcov_sub;rw[Nat.card_Icc] at h0;change w_nat≤_ at h0;dsimp only[span_nat];omega
 have hw_le_R:w_nat≤ R_s-l_min+1:=by
  have hBcov_subR:B_cov⊆Icc l_min R_s:=by
   intro x hx;obtain⟨hxB,hxl⟩:=Za.mp hx;obtain⟨i,hi,rfl⟩:=(hBs_eq x).mp hxB
   have:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
   exact Zb.mpr ⟨hxl,by dsimp only[R_s];omega⟩
  have h0:=Zm hBcov_subR;rw[Nat.card_Icc] at h0;change w_nat≤_ at h0;omega
 have hF1_R:(w*(g+t)-w^2/2)*(N:ℝ)^2-(N:ℝ)≤(F1.card:ℝ):=by
  have h1:(2:ℝ)*(F1.card:ℝ)=((w_nat*(w_nat-1):ℕ):ℝ)+2*(w_nat:ℝ)*((span_nat-w_nat:ℕ):ℝ):=by
   have:((2*F1.card:ℕ):ℝ)=((w_nat*(w_nat-1)+2*w_nat*(span_nat-w_nat):ℕ):ℝ):=by exact_mod_cast hF1_card
   rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at this;simpa using this
  have hw_sub:(w_nat:ℝ)^2-(w_nat:ℝ)≤((w_nat*(w_nat-1):ℕ):ℝ):=by
   rcases Nat.eq_zero_or_pos w_nat with hw0|hwpos
   ·rw[hw0];simp
   ·rw[Nat.cast_mul,Nat.cast_sub hwpos,Nat.cast_one];nlinarith
  have hsp_eq:(span_nat:ℝ)=((c-R_s:ℕ):ℝ)+((R_s-l_min:ℕ):ℝ):=by
   have:span_nat=(c-R_s)+(R_s-l_min):=by omega
   exact_mod_cast this
  have hsw:((span_nat-w_nat:ℕ):ℝ)=(span_nat:ℝ)-(w_nat:ℝ):=by rw[Nat.cast_sub hw_le_span]
  have hw_leN:(w_nat:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:w_nat≤ N)
  have halg:(w*(g+t)-w^2/2)*(N:ℝ)^2 =(w_nat:ℝ)*(((c-R_s:ℕ):ℝ)+((R_s-l_min:ℕ):ℝ))-(w_nat:ℝ)^2/2:=by dsimp only[w,g,t];field_simp
  rw[hsw,hsp_eq] at h1;linarith
 have hPfree_R:(P_free.card:ℝ)≤(t-w)*y*(N:ℝ)^2+(N:ℝ):=by
  have h1:(P_free.card:ℝ)≤((R_s-l_min+1-w_nat:ℕ):ℝ)*((N-c:ℕ):ℝ):=by exact_mod_cast hPfree_le
  rw[Nat.cast_sub hw_le_R] at h1;push_cast at h1
  have hNc_le:((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.sub_le N c)
  have halg:(t-w)*y*(N:ℝ)^2=(((R_s-l_min:ℕ):ℝ)-(w_nat:ℝ))*((N-c:ℕ):ℝ):=by dsimp only[t,w,y];field_simp
  linarith
 have hcore_R:((Qa c B_s Q_c).card:ℝ)+(P1_c.card:ℝ) ≤((mb-mb^2/2)+((t-w)*y-w*(g+t)+w^2/2))*(N:ℝ)^2+3*(N:ℝ):=by
  have hPbdy_R:(P_bdy.card:ℝ)≤(N:ℝ):=by exact_mod_cast hPbdy_le
  have hP1_R:(P1_c.card:ℝ)=(P_bdy.card:ℝ)+(P_hit.card:ℝ)+(P_free.card:ℝ):=by
   have:P1_c.card=P_bdy.card+P_hit.card+P_free.card:=by omega
   exact_mod_cast this
  have halg:(mb-mb^2/2)*(N:ℝ)^2=(m_b:ℝ)*(N:ℝ)-(m_b:ℝ)^2/2:=by dsimp only[mb];field_simp
  linarith
 have hd₀_R:(1:ℝ)≤(d₀:ℝ):=by exact_mod_cast hd₀
 have hg_nn:0≤ g:=div_nonneg (Nat.cast_nonneg _) hN_pos.le;have hy_nn:0≤ y:=div_nonneg (Nat.cast_nonneg _) hN_pos.le;have ht_nn:0≤ t:=div_nonneg (Nat.cast_nonneg _) hN_pos.le;have hw_nn:0≤ w:=div_nonneg (Nat.cast_nonneg _) hN_pos.le
 have hw_le_t1:w≤ t+1/(N:ℝ):=by
  have h1:(w_nat:ℝ)≤((R_s-l_min:ℕ):ℝ)+1:=by exact_mod_cast hw_le_R
  dsimp only[w,t];rw[←add_div];exact div_le_div_of_nonneg_right h1 hN_pos.le
 by_cases hLl:L_s≤ l_min
 ·have hw_ge_td:t/(d₀:ℝ)≤ w:=by
   set q:=(R_s-l_min)/d₀
   have hsub_cov:(range (q+1)).image (fun j=>R_s-j*d₀)⊆B_cov:=by
    intro x hx;obtain⟨j,hj,rfl⟩:=Zi.mp hx;have hjle:j≤ q:=Nat.lt_succ_iff.mp (mem_range.mp hj);have hjd:j*d₀≤ R_s-l_min:=(Yc d₀ hjle).trans (Nat.div_mul_le_self _ _)
    have hjm:j≤ m_b-1:=by
     have:j*d₀≤(m_b-1)*d₀:=by dsimp only[R_s] at hjd;omega
     exact Nat.le_of_mul_le_mul_right this (by omega)
    refine Za.mpr ⟨(hBs_eq _).mpr ⟨m_b-1-j,by omega,?_⟩,by omega⟩
    have:(m_b-1-j)*d₀+j*d₀=(m_b-1)*d₀:=by rw[←Nat.add_mul];congr 1;omega
    dsimp only[R_s];omega
   have hinj_j:Set.InjOn (fun j=>R_s-j*d₀) ((range (q+1)):Set ℕ):=by
    intro j₁ h1 j₂ h2 heq;dsimp only at heq;have h1':j₁*d₀≤ R_s-l_min:=(Yc d₀ (Nat.lt_succ_iff.mp (mem_range.mp (Zc.mp h1)))).trans (Nat.div_mul_le_self _ _);have h2':j₂*d₀≤ R_s-l_min:=(Yc d₀ (Nat.lt_succ_iff.mp (mem_range.mp (Zc.mp h2)))).trans (Nat.div_mul_le_self _ _)
    exact Nat.eq_of_mul_eq_mul_right (by omega:0< d₀) (by omega)
   have hcard_ge:q+1≤ w_nat:=by
    have:=Zm hsub_cov
    rwa[card_image_of_injOn hinj_j,card_range] at this
   have hdiv:R_s-l_min<(q+1)*d₀:=by rw[mul_comm];exact Nat.lt_mul_div_succ _ (by omega)
   have h1R:((R_s-l_min:ℕ):ℝ)≤(w_nat:ℝ)*(d₀:ℝ):=by exact_mod_cast (le_of_lt hdiv).trans (Yc d₀ hcard_ge)
   dsimp only[t,w]
   rw[div_div,div_le_div_iff₀ (by positivity) hN_pos]
   nlinarith
  have hw1:w≤1:=(div_le_one hN_pos).mpr (by exact_mod_cast (by omega:w_nat≤ N))
  have halg:=V2 (d₀:ℝ) (N:ℝ) t w y g mb hd₀_R hN_pos ht_nn hy_nn hg_nn hw1 hw_ge_td hw_le_t1;have hmul:=Zo halg (sq_nonneg (N:ℝ))
  have h1N:(1/(N:ℝ))*(N:ℝ)^2=(N:ℝ):=by field_simp
  have herr:4*(N:ℝ)≤12*(d₀:ℝ)*(N:ℝ):=by nlinarith only[hd₀_R,hN_pos]
  rw[add_mul _ (1/(N:ℝ)),h1N] at hmul;linarith only[hcore_R,hmul,herr]
 ·have hBcov_eq:B_cov=B_s:=by
   ext x;simp only[B_cov,Za,and_iff_left_iff_imp];intro hx;obtain⟨i,-,rfl⟩:=(hBs_eq x).mp hx;omega
  have hw_eq:w=mb:=by dsimp only[w,mb,w_nat];rw[hBcov_eq,hBs_card]
  have ht_ge:(d₀:ℝ)*mb-(d₀:ℝ)/(N:ℝ)≤ t:=by
   have h1:(m_b-1)*d₀≤ R_s-l_min:=by dsimp only[R_s];omega
   have h1R:((m_b-1:ℕ):ℝ)*(d₀:ℝ)≤((R_s-l_min:ℕ):ℝ):=by exact_mod_cast h1
   have h2:=div_le_div_of_nonneg_right h1R hN_pos.le;rw[Nat.cast_sub hmb,Nat.cast_one] at h2;dsimp only[t,mb]
   linarith[show ((m_b:ℝ)-1)*(d₀:ℝ)/(N:ℝ)=(d₀:ℝ)*((m_b:ℝ)/(N:ℝ))-(d₀:ℝ)/(N:ℝ) by ring]
  have ht_le:t≤1-y-g:=by
   have h1:(R_s-l_min)+(c-R_s)+(N-c)≤ N:=by omega
   have h1R:((R_s-l_min:ℕ):ℝ)+((c-R_s:ℕ):ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast h1
   dsimp only[t,g,y];have h2:=div_le_div_of_nonneg_right h1R hN_pos.le;rw[div_self hN_pos.ne'] at h2;linarith[add_div ((R_s-l_min:ℕ):ℝ) ((c-R_s:ℕ):ℝ) (N:ℝ),add_div (((R_s-l_min:ℕ):ℝ)+((c-R_s:ℕ):ℝ)) ((N-c:ℕ):ℝ) (N:ℝ)]
  have hmb_nn:0≤ mb:=div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hmb1:mb≤1:=by
   have:m_b≤ N:=by
    have:B_s.card≤(Icc 1 N).card:=Zm (hBs_sub.trans (Finset.erase_subset _ _))
    rw[hBs_card,Nat.card_Icc] at this;omega
   exact (div_le_one hN_pos).mpr (by exact_mod_cast this)
  rw[hw_eq] at hcore_R;have halg:=V1 (d₀:ℝ) (N:ℝ) t y g mb hd₀_R hN_pos hy_nn hmb_nn hmb1 ht_ge ht_le;have hmul:=Zo halg (sq_nonneg (N:ℝ))
  have hdN:((d₀:ℝ)/(N:ℝ))*(N:ℝ)^2=(d₀:ℝ)*(N:ℝ):=by field_simp
  have herr:3*(N:ℝ)+(d₀:ℝ)*(N:ℝ)≤12*(d₀:ℝ)*(N:ℝ):=by nlinarith only[hd₀_R,hN_pos]
  rw[add_mul _ ((d₀:ℝ)/(N:ℝ)),hdN] at hmul;linarith only[hcore_R,hmul,herr]

end Szabo272
