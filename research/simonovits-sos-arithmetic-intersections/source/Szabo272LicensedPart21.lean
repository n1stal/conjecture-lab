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
public import Szabo272LicensedPart20

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Xn (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (P1_c Q_c:Zf (Zf ℕ)) (B:Zf ℕ)
  (hF:Zt N (P1_c∪Q_c))
  (hdisj:Disjoint P1_c Q_c)
  (hP1:∀ A∈P1_c,IsAP A/\2≤ A.card/\c∈A/\apStep A=1)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hB_sub:B⊆(Icc 1 N).erase c) :
  ((Qa c B Q_c).card:ℝ)+(P1_c.card:ℝ) ≤(B.card:ℝ)*(N:ℝ)-(B.card:ℝ)^2/2+((N:ℝ)-(B.card:ℝ))^2/4+2*(N:ℝ):=by
 classical
 have hQ_sub:Zt N Q_c :=⟨(Zs (s₁:=P1_c)).trans hF.1,fun S hS T hT hST =>
   hF.2 (Zc.mpr (Zg _ (Zc.mp hS)))
    (Zc.mpr (Zg _ (Zc.mp hT))) hST⟩
 have hIcc:∀ A∈P1_c,∃ L R:ℕ,1≤ L/\L≤ c/\c≤ R/\R≤ N/\A=Icc L R:=by
  intro A hA;have hsubA:A⊆Icc 1 N:=Zy.mp (hF.1 (Ze _ hA));obtain⟨u,v,huc,hvN,hAeq⟩:=W0 hsubA (hP1 A hA).1 (hP1 A hA).2.1 (hP1 A hA).2.2.1;rw[(hP1 A hA).2.2.2] at huc hvN hAeq;simp only[mul_one] at huc hvN hAeq
  refine⟨c-u,c+v,by omega,by omega,by omega,by omega,?_⟩
  ext x;rw[hAeq x,Zb]
  constructor
  ·rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩) <;> omega
  ·intro ⟨h1,h2⟩
   rcases le_total x c with hle|hge
   ·left;exact⟨c-x,by omega,by omega⟩
   ·right;exact⟨x-c,by omega,by omega⟩
 let getL:Zf ℕ->ℕ:=fun A=>if hA:A∈P1_c then (hIcc A hA).choose else 0
 let getR:Zf ℕ->ℕ:=fun A=>if hA:A∈P1_c then (hIcc A hA).choose_spec.choose else 0
 have hLR:∀ A∈P1_c,1≤ getL A/\getL A≤ c/\c≤ getR A/\getR A≤ N/\A=Icc (getL A) (getR A):=by intro A hA;simpa only [getL,getR,dif_pos hA] using (hIcc A hA).choose_spec.choose_spec
 set P_bdy:=P1_c.filter (fun A=>getL A=c\/getR A=c)
 set P_hit:=P1_c.filter (fun A=>getL A< c/\c< getR A/\(getL A∈B\/getR A∈B))
 set P_free:=P1_c.filter (fun A=>getL A< c/\c< getR A/\getL A∉B/\getR A∉B)
 have hcov:P1_c⊆P_bdy∪P_hit∪P_free:=by
  intro A hA;obtain⟨_,hLc,hcR,_,_⟩:=hLR A hA
  by_cases hb:getL A=c\/getR A=c
  ·exact Ze _ (Ze _ (Za.mpr ⟨hA,hb⟩))
  ·by_cases hh:getL A∈B\/getR A∈B
   ·exact Ze _ (Zg _ (Za.mpr ⟨hA,by omega,by omega,hh⟩))
   ·push Not at hh
    exact Zg _ (Za.mpr ⟨hA,by omega,by omega,hh.1,hh.2⟩)
 have hinj_LR:Set.InjOn (fun A=>(getL A,getR A)) (P1_c:Set (Zf ℕ)):=by intro A hA B' hB' heq;have h1:getL A=getL B':=congrArg Prod.fst heq;have h2:getR A=getR B':=congrArg Prod.snd heq;rw[(hLR A (Zc.mp hA)).2.2.2.2,(hLR B' (Zc.mp hB')).2.2.2.2,h1,h2]
 have hPbdy_le:P_bdy.card≤ N+1:=by
  have hmaps:Set.MapsTo (fun A=>(getL A,getR A)) (P_bdy:Set (Zf ℕ))
    ((({c} ×ˢ Icc c N)∪(Icc 1 c ×ˢ {c}):Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAP,hb⟩:=Za.mp (Zc.mp hA);obtain⟨h1,hLc,hcR,hRN,-⟩:=hLR A hAP;rw[Zc,Zd]
   rcases hb with hL|hR
   ·left;exact Zh.mpr ⟨Zj.mpr hL,Zb.mpr ⟨hcR,hRN⟩⟩
   ·right;exact Zh.mpr ⟨Zb.mpr ⟨h1,hLc⟩,Zj.mpr hR⟩
  have hcI:=Zb.mp hc
  calc P_bdy.card≤(({c} ×ˢ Icc c N)∪(Icc 1 c ×ˢ {c})).card :=
        card_le_card_of_injOn _ hmaps (hinj_LR.mono (Finset.coe_subset.mpr (Zl _ _)))
    _≤({c} ×ˢ Icc c N).card+(Icc 1 c ×ˢ {c}).card:=Yh _ _
    _=(N+1-c)+c:=by simp[Nat.card_Icc]
    _=N+1:=by omega
 let Forbid:=P_hit.image (fun A=>({getL A,getR A}:Zf ℕ))
 have hF_card:Forbid.card=P_hit.card:=by
  refine card_image_of_injOn fun A hA A' hA' heq=>?_
  obtain⟨hAP,hLA,hRA,-⟩:=Za.mp (Zc.mp hA);obtain⟨hA'P,hLA',hRA',-⟩:=Za.mp (Zc.mp hA')
  have hm1:getL A∈({getL A',getR A'}:Zf ℕ):=by rw[←heq];simp
  have hm2:getR A∈({getL A',getR A'}:Zf ℕ):=by rw[←heq];simp
  simp only[Zx,Zj] at hm1 hm2
  have hpair:(getL A,getR A)=(getL A',getR A'):=Prod.ext (by omega) (by omega)
  exact hinj_LR (Zc.mpr hAP) (Zc.mpr hA'P) hpair
 have hF_sub:Forbid⊆Qj N c B:=by
  intro e he;obtain⟨A,hA,rfl⟩:=Zi.mp he;obtain⟨hAP,hL,hR,hh⟩:=Za.mp hA;obtain⟨h1,-,-,hRN,-⟩:=hLR A hAP
  refine Za.mpr ⟨Zz.mpr ⟨fun z hz=>?_,?_⟩,?_⟩
  ·simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl <;> exact Zw.mpr ⟨by omega,Zb.mpr ⟨by omega,by omega⟩⟩
  ·rw[card_insert_of_notMem (Finset.notMem_singleton.mpr (by omega)),card_singleton]
  ·rcases hh with hLB|hRB
   ·exact⟨getL A,Zn.mpr ⟨by simp,hLB⟩⟩
   ·exact⟨getR A,Zn.mpr ⟨by simp,hRB⟩⟩
 have hF_disj:∀ S∈Q_c,Disjoint (Qs c S) Forbid:=by
  intro S hSQ;rw[Zk];intro e heS heF;obtain⟨A,hA,rfl⟩:=Zi.mp heF;have hAP:=(Za.mp hA).1;obtain⟨_,hLc,hcR,_,hAeq⟩:=hLR A hAP
  have hsubA:({getL A,getR A}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rw[hAeq,Zb];rcases hz with rfl|rfl <;> omega
  have hSA:S≠A:=fun h=>Zk.mp hdisj hAP (h ▸ hSQ)
  exact Qt hF (Zg _ hSQ) (Ze _ hAP)
   hSA (hP1 A hAP).2.2.1 heS hsubA
 have hhit_bd:=Qq (P:=B) hQ_sub (fun S hS=>(hQc S hS).2) hF_sub hF_disj
 rw[hF_card] at hhit_bd;set Lset:=(Icc 1 (c-1)) \ B;set Rset:=(Icc (c+1) N) \ B
 have hPfree_le:P_free.card≤ Lset.card*Rset.card:=by
  have hmaps:Set.MapsTo (fun A=>(getL A,getR A)) (P_free:Set (Zf ℕ)) ((Lset ×ˢ Rset:Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAP,hL,hR,hLB,hRB⟩:=Za.mp (Zc.mp hA);obtain⟨h1,-,-,hRN,-⟩:=hLR A hAP
   exact Zc.mpr (Zh.mpr
    ⟨Ye.mpr ⟨Zb.mpr ⟨h1,by omega⟩,hLB⟩,Ye.mpr ⟨Zb.mpr ⟨by omega,hRN⟩,hRB⟩⟩)
  exact (card_le_card_of_injOn _ hmaps (hinj_LR.mono (Finset.coe_subset.mpr (Zl _ _)))).trans
   (by rw[card_product])
 have hLR_sum:Lset.card+Rset.card+B.card=N-1:=by
  have hdisj_LR:Disjoint Lset Rset:=by
   rw[Zk];intro x h1 h2
   have:=(Zb.mp (Ye.mp h1).1).2
   have:=(Zb.mp (Ye.mp h2).1).1;omega
  have hunion:Lset∪Rset=((Icc 1 N).erase c) \ B:=by
   ext x;simp only[Lset,Rset,Zd,Ye,Zb,Zw];have hcI:=Zb.mp hc
   by_cases hxB:x∈B <;> simp[hxB];omega
  have h1:=Yb hB_sub;rw[←hunion,Zq hdisj_LR,card_erase_of_mem hc,Nat.card_Icc] at h1;omega
 have hP1_le:P1_c.card≤ P_bdy.card+P_hit.card+P_free.card:=by have h1:=(Zm hcov).trans (Yh _ _);have h2:=Yh P_bdy P_hit;omega
 have hHP_R:((Qa c B Q_c).card:ℝ)+(P_hit.card:ℝ) ≤(B.card:ℝ)*(N:ℝ)-(B.card:ℝ)^2/2 :=(by exact_mod_cast hhit_bd:((Qa c B Q_c).card:ℝ)+(P_hit.card:ℝ)≤((Qj N c B).card:ℝ)).trans
   (Wc N c hc B hB_sub)
 have hPfree_R:(P_free.card:ℝ)≤((N:ℝ)-(B.card:ℝ))^2/4:=by
  have h1:(P_free.card:ℝ)≤(Lset.card:ℝ)*(Rset.card:ℝ):=by exact_mod_cast hPfree_le
  have h2:(Lset.card:ℝ)+(Rset.card:ℝ)≤(N:ℝ)-(B.card:ℝ):=by
   have:Lset.card+Rset.card+B.card≤ N:=by omega
   have hR:(Lset.card:ℝ)+(Rset.card:ℝ)+(B.card:ℝ)≤(N:ℝ):=by exact_mod_cast this
   linarith
  nlinarith[sq_nonneg ((Lset.card:ℝ)-(Rset.card:ℝ))]
 have hPbdy_R:(P_bdy.card:ℝ)≤2*(N:ℝ):=by
  have:P_bdy.card≤2*N:=by omega
  exact_mod_cast this
 have hP1_R:(P1_c.card:ℝ)≤(P_bdy.card:ℝ)+(P_hit.card:ℝ)+(P_free.card:ℝ):=by exact_mod_cast hP1_le
 linarith
lemma Xh (N c R₁:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N) (hR1:R₁< c)
  (P_c:Zf (Zf ℕ))
  (hPc_sub:∀ A∈P_c,A⊆Icc 1 N)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPc_left:∀ A∈P_c,∃ z∈A,z≤ R₁) :
  (((P_c.filter (fun A=>apStep A=1)).card:ℝ)≤(R₁:ℝ)*((N-c:ℕ):ℝ)+2*(N:ℝ)) ∧
  (((P_c.filter (fun A=>2≤ apStep A)).card:ℝ) ≤(645/1000:ℝ)*(R₁:ℝ)*((N-c:ℕ):ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)) ∧
  ((∀ A∈P_c,Odd (apStep A)) →
   ((P_c.filter (fun A=>2≤ apStep A)).card:ℝ) ≤(235/1000:ℝ)*(R₁:ℝ)*((N-c:ℕ):ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)):=by
 classical
 have hUV_ex:∀ A∈P_c,∃ u v:ℕ,u*apStep A< c/\c+v*apStep A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ u,x=c-i*apStep A)\/(∃ j≤ v,x=c+j*apStep A)) :=
  fun A hA=>W0 (hPc_sub A hA) (hPc A hA).1 (hPc A hA).2.1 (hPc A hA).2.2
 let getU:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hUV_ex A hA).choose else 0
 let getV:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hUV_ex A hA).choose_spec.choose else 0
 have hUV:∀ A∈P_c,getU A*apStep A< c/\c+getV A*apStep A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ getU A,x=c-i*apStep A)\/(∃ j≤ getV A,x=c+j*apStep A)):=by
  intro A hA;simpa only [getU,getV,dif_pos hA] using (hUV_ex A hA).choose_spec.choose_spec
 have hper_d:∀ d:ℕ,1≤ d →
   (((P_c.filter (fun A=>apStep A=d)).card:ℝ) ≤((R₁:ℝ)/(d:ℝ)+1)*(((N-c:ℕ):ℝ)/(d:ℝ)+1)):=by
  intro d hd1
  set Pd:=P_c.filter (fun A=>apStep A=d)
  set uLo:=(c-R₁+d-1)/d;set uHi:=(c-1)/d;set vHi:=(N-c)/d
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd:Set (Zf ℕ))
    (((Icc uLo uHi) ×ˢ (Icc 0 vHi):Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;obtain⟨hAPc,hAd⟩:=Za.mp (Zc.mp hA);obtain⟨huc,hvN,hAeq⟩:=hUV A hAPc;rw[hAd] at huc hvN hAeq;obtain⟨z,hzA,hzR⟩:=hPc_left A hAPc
   have hu_ge:c-R₁≤ getU A*d:=by
    rcases (hAeq z).mp hzA with ⟨i,hi,rfl⟩|⟨j,-,rfl⟩
    ·have:i*d≤ getU A*d:=Yc d hi;omega
    ·omega
   have hu_lo:uLo≤ getU A:=by
    dsimp only[uLo]
    exact (Nat.div_le_iff_le_mul_add_pred hd1).mpr (by rw[mul_comm];omega)
   have hu_hi:getU A≤ uHi:=(Nat.le_div_iff_mul_le hd1).mpr (by omega)
   have hv_hi:getV A≤ vHi:=(Nat.le_div_iff_mul_le hd1).mpr (by omega)
   exact Zc.mpr (Zh.mpr
    ⟨Zb.mpr ⟨hu_lo,hu_hi⟩,Zb.mpr ⟨Nat.zero_le _,hv_hi⟩⟩)
  have hinj:Set.InjOn (fun A=>(getU A,getV A)) (Pd:Set (Zf ℕ)):=by intro A hA B hB heq;obtain⟨hAPc,hAd⟩:=Za.mp (Zc.mp hA);obtain⟨hBPc,hBd⟩:=Za.mp (Zc.mp hB);have h1:getU A=getU B:=congrArg Prod.fst heq;have h2:getV A=getV B:=congrArg Prod.snd heq;ext x;rw[(hUV A hAPc).2.2 x,(hUV B hBPc).2.2 x,hAd,hBd,h1,h2]
  have hcard:Pd.card≤(Icc uLo uHi).card*(Icc 0 vHi).card:=by
   exact (card_le_card_of_injOn _ hmaps hinj).trans (by rw[card_product])
  have hu_cnt:((Icc uLo uHi).card:ℝ)≤(R₁:ℝ)/(d:ℝ)+1:=by
   rw[Nat.card_Icc]
   by_cases hle:uLo≤ uHi
   ·have hmul:(uHi-uLo)*d≤ R₁:=by
     have h1:uHi*d≤ c-1:=Nat.div_mul_le_self (c-1) d
     have h2:c-R₁≤ uLo*d:=by
      have:=Nat.lt_mul_div_succ (c-R₁+d-1) hd1
      have:c-R₁+d-1<(uLo+1)*d:=by rw[mul_comm];exact this
      have:(uLo+1)*d=uLo*d+d:=by ring
      omega
     rw[Nat.sub_mul];omega
    have hd_pos:(0:ℝ)<(d:ℝ):=by exact_mod_cast hd1
    have hmulR:((uHi-uLo:ℕ):ℝ)*(d:ℝ)≤(R₁:ℝ):=by exact_mod_cast hmul
    have hdiv:((uHi-uLo:ℕ):ℝ)≤(R₁:ℝ)/(d:ℝ):=(le_div_iff₀ hd_pos).mpr hmulR
    have heq:((uHi+1-uLo:ℕ):ℝ)=((uHi-uLo:ℕ):ℝ)+1:=by
     rw[show uHi+1-uLo=(uHi-uLo)+1 by omega];push_cast;rfl
    linarith
   ·have:uHi+1-uLo=0:=by omega
    rw[this,Nat.cast_zero];positivity
  have hv_cnt:((Icc 0 vHi).card:ℝ)≤((N-c:ℕ):ℝ)/(d:ℝ)+1:=by rw[Nat.card_Icc,Nat.sub_zero];push_cast;linarith[Nat.cast_div_le (m:=N-c) (n:=d) (α:=ℝ)]
  have hcardR:(Pd.card:ℝ)≤((Icc uLo uHi).card:ℝ)*((Icc 0 vHi).card:ℝ):=by exact_mod_cast hcard
  exact hcardR.trans (mul_le_mul hu_cnt hv_cnt (Nat.cast_nonneg _) (by positivity))
 have hcN:=(Zb.mp hc).2
 have hR1N:(R₁:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:R₁≤ N)
 have hNcN:((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.sub_le N c)
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 have hsum_err:∀ S:Zf ℕ,S⊆Icc 2 N →
   ∑ d∈S,(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1)≤4*(N:ℝ)*(log (N:ℝ)+2):=by
  intro S hS
  have h1:∀ d∈S,((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1 ≤2*(N:ℝ)*((1:ℝ)/(d:ℝ))+1:=by
   intro d hd
   have hdpos:(0:ℝ)<(d:ℝ):=by exact_mod_cast (by have:=(Zb.mp (hS hd)).1;omega:0< d)
   have:((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)≤(2*(N:ℝ))/(d:ℝ) :=div_le_div_of_nonneg_right (by linarith) hdpos.le
   linarith[show (2*(N:ℝ))/(d:ℝ)=2*(N:ℝ)*((1:ℝ)/(d:ℝ)) by ring]
  have hsub1:S⊆Icc 1 N:=fun d hd=>by
   have h:=Zb.mp (hS hd);exact Zb.mpr ⟨by omega,h.2⟩
  have hharm:∑ d∈S,(1:ℝ)/(d:ℝ)≤ log (N:ℝ)+1 :=(sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _=>by positivity)).trans (Q0 N hN)
  have hScard:(S.card:ℝ)≤(N:ℝ):=by
   have:=Zm hsub1;rw[Nat.card_Icc] at this;exact_mod_cast (by omega:S.card≤ N)
  calc ∑ d∈S,(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1)
      ≤ ∑ d∈S,(2*(N:ℝ)*((1:ℝ)/(d:ℝ))+1):=Finset.sum_le_sum h1
    _=2*(N:ℝ)*(∑ d∈S,(1:ℝ)/(d:ℝ))+(S.card:ℝ):=by
        rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
    _≤2*(N:ℝ)*(log (N:ℝ)+1)+(N:ℝ):=by nlinarith
    _≤4*(N:ℝ)*(log (N:ℝ)+2):=by nlinarith
 refine⟨?_,?_,?_⟩
 ·have h1:=hper_d 1 (by omega)
  simp only[Nat.cast_one,div_one] at h1
  have hsum1:(R₁:ℝ)+((N-c:ℕ):ℝ)+1≤2*(N:ℝ):=by
   have:R₁+(N-c)+1≤2*N:=by omega
   exact_mod_cast this
  nlinarith
 ·have hpart:(P_c.filter (fun A=>2≤ apStep A)).card =∑ d∈Icc 2 N,(P_c.filter (fun A=>apStep A=d)).card:=by
   rw[←card_biUnion]
   ·congr 1;ext A;simp only[mem_biUnion,Zb,Za]
    constructor
    ·rintro⟨hA,h2⟩
     have hdN:=(Qg (hPc_sub A hA) (hPc A hA).1 (hPc A hA).2.1).2.1;exact⟨apStep A,⟨h2,hdN⟩,hA,rfl⟩
    ·rintro⟨d,⟨h2,-⟩,hA,rfl⟩;exact⟨hA,h2⟩
   ·intro d₁ _ d₂ _ hne;simp only[Function.onFun];rw[Zk]
    intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
  have hsum_inv2:∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)^2≤645/1000:=by
   have h1:=W3 N
   have hsplit:∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ)^2 =1+∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)^2:=by
    have hdisj:Disjoint ({1}:Zf ℕ) (Icc 2 N):=by rw[Zk];intro d h1' h2';simp at h1';have:=(Zb.mp h2').1;omega
    have heq:Icc 1 N={1}∪Icc 2 N:=by ext d;simp only[Zb,Zd,Zj];omega
    rw[heq,Finset.sum_union hdisj,Finset.sum_singleton];norm_num
   linarith
  have hcast:((P_c.filter (fun A=>2≤ apStep A)).card:ℝ) =∑ d∈Icc 2 N,((P_c.filter (fun A=>apStep A=d)).card:ℝ):=by exact_mod_cast hpart
  rw[hcast]
  have hstep:∀ d∈Icc 2 N,((P_c.filter (fun A=>apStep A=d)).card:ℝ) ≤(R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by
   intro d hd
   have h1:=hper_d d (by have:=(Zb.mp hd).1;omega)
   have heq:((R₁:ℝ)/(d:ℝ)+1)*(((N-c:ℕ):ℝ)/(d:ℝ)+1) =(R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by ring
   linarith
  calc ∑ d∈Icc 2 N,((P_c.filter (fun A=>apStep A=d)).card:ℝ)
      ≤ ∑ d∈Icc 2 N,((R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1)):=Finset.sum_le_sum hstep
    _=(R₁:ℝ)*((N-c:ℕ):ℝ)*(∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)^2) +
        ∑ d∈Icc 2 N,(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by
        rw[Finset.sum_add_distrib,←Finset.mul_sum]
    _≤(645/1000:ℝ)*(R₁:ℝ)*((N-c:ℕ):ℝ)+4*(N:ℝ)*(log (N:ℝ)+2):=by
        have h1:=Zp hsum_inv2 (by positivity:(0:ℝ)≤(R₁:ℝ)*((N-c:ℕ):ℝ))
        have h2:=hsum_err (Icc 2 N) Subset.rfl;linarith
 ·intro hodd
  set S_odd:=(Icc 2 N).filter Odd
  have hpart:(P_c.filter (fun A=>2≤ apStep A)).card =∑ d∈S_odd,(P_c.filter (fun A=>apStep A=d)).card:=by
   rw[←card_biUnion]
   ·congr 1;ext A;simp only[S_odd,mem_biUnion,Za,Zb]
    constructor
    ·rintro⟨hA,h2⟩
     have hdN:=(Qg (hPc_sub A hA) (hPc A hA).1 (hPc A hA).2.1).2.1;exact⟨apStep A,⟨⟨h2,hdN⟩,hodd A hA⟩,hA,rfl⟩
    ·rintro⟨d,⟨⟨h2,-⟩,-⟩,hA,rfl⟩;exact⟨hA,h2⟩
   ·intro d₁ _ d₂ _ hne;simp only[Function.onFun];rw[Zk]
    intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
  have hsum_inv_odd:∑ d∈S_odd,(1:ℝ)/(d:ℝ)^2≤235/1000:=by
   have h1:=Xa N
   have hsplit:∑ d∈(Icc 1 N).filter Odd,(1:ℝ)/(d:ℝ)^2 =1+∑ d∈S_odd,(1:ℝ)/(d:ℝ)^2:=by
    have hdisj:Disjoint ({1}:Zf ℕ) S_odd:=by
     rw[Zk];intro d h1' h2';simp at h1'
     have:=(Zb.mp (Za.mp h2').1).1;omega
    have heq:(Icc 1 N).filter Odd={1}∪S_odd:=by
     ext d;simp only[S_odd,Za,Zb,Zd,Zj]
     constructor
     ·rintro⟨⟨h1',h2'⟩,ho⟩
      rcases eq_or_lt_of_le h1' with rfl|hgt
      ·left;rfl
      ·right;exact⟨⟨by omega,h2'⟩,ho⟩
     ·rintro (rfl|⟨⟨h1',h2'⟩,ho⟩)
      ·exact⟨⟨le_rfl,hN⟩,⟨0,rfl⟩⟩
      ·exact⟨⟨by omega,h2'⟩,ho⟩
    rw[heq,Finset.sum_union hdisj,Finset.sum_singleton];norm_num
   linarith
  have hcast:((P_c.filter (fun A=>2≤ apStep A)).card:ℝ) =∑ d∈S_odd,((P_c.filter (fun A=>apStep A=d)).card:ℝ):=by exact_mod_cast hpart
  rw[hcast]
  have hstep:∀ d∈S_odd,((P_c.filter (fun A=>apStep A=d)).card:ℝ) ≤(R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by
   intro d hd
   have h1:=hper_d d (by have:=(Zb.mp (Za.mp hd).1).1;omega)
   have heq:((R₁:ℝ)/(d:ℝ)+1)*(((N-c:ℕ):ℝ)/(d:ℝ)+1) =(R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by ring
   linarith
  calc ∑ d∈S_odd,((P_c.filter (fun A=>apStep A=d)).card:ℝ)
      ≤ ∑ d∈S_odd,((R₁:ℝ)*((N-c:ℕ):ℝ)*((1:ℝ)/(d:ℝ)^2) +(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1)):=Finset.sum_le_sum hstep
    _=(R₁:ℝ)*((N-c:ℕ):ℝ)*(∑ d∈S_odd,(1:ℝ)/(d:ℝ)^2) +
        ∑ d∈S_odd,(((R₁:ℝ)+((N-c:ℕ):ℝ))/(d:ℝ)+1):=by
        rw[Finset.sum_add_distrib,←Finset.mul_sum]
    _≤(235/1000:ℝ)*(R₁:ℝ)*((N-c:ℕ):ℝ)+4*(N:ℝ)*(log (N:ℝ)+2):=by
        have h1:=Zp hsum_inv_odd (by positivity:(0:ℝ)≤(R₁:ℝ)*((N-c:ℕ):ℝ))
        have h2:=hsum_err S_odd (Zl _ _);linarith

end Szabo272
