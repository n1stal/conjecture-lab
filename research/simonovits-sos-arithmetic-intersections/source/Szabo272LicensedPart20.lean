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
public import Szabo272LicensedPart19

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vj (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (P_c Q_c:Zf (Zf ℕ))
  (hF:Zt N (P_c∪Q_c))
  (hdisj:Disjoint P_c Q_c)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)≤(N:ℝ)^2/2+200*(N:ℝ)*(log (N:ℝ)+2)^2:=by
 classical
 have hQ_ex:∀ S∈Q_c,∃ e∈Qs c S,True:=by
  intro S hS;obtain⟨x,y,hxS,hyS,hxc,hyc,hxy,hbad⟩:=Vs (hQc S hS).2 (hQc S hS).1
  refine⟨{x,y},(Wm c S {x,y}).mpr ⟨by simp[hxc.symm,hyc.symm],?_,hbad⟩,trivial⟩
  rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hxy),card_singleton]
 let eQ:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈Q_c then (hQ_ex S hS).choose else ∅
 have heQ:∀ S∈Q_c,eQ S∈Qs c S:=by
  intro S hS;exact ((by simpa only [eQ,dif_pos hS] using (hQ_ex S hS).choose_spec):_/\True).1
 set Eq:=Q_c.image eQ
 have hEq_card:Eq.card=Q_c.card:=by
  refine card_image_of_injOn fun S hS T hT heq=>?_
  by_contra hST;have hS':=Zc.mp hS;have hT':=Zc.mp hT;have hdisj_bp:=W6 hF (Zg _ hS') (Zg _ hT') hST (hQc T hT').2;exact Zk.mp hdisj_bp (heQ S hS') (heq ▸ heQ T hT')
 have hEq_sub:Eq⊆((Icc 1 N).erase c).powersetCard 2:=by intro e he;obtain⟨S,hS,rfl⟩:=Zi.mp he;exact Wd (Zy.mp (hF.1 (Zg _ hS))) (heQ S hS)
 obtain⟨E_P,hEP_sub,hEP_ap,-,hPc_bd⟩:=Wx N c hN hc P_c
  (fun A hA=>Zy.mp (hF.1 (Ze _ hA))) hPc
 have hEq_disj_EP:Disjoint Eq E_P:=by
  rw[Zk];intro e heQ' heEP;obtain⟨S,hSQ,rfl⟩:=Zi.mp heQ';obtain⟨A,hAPc,hsubA⟩:=hEP_ap _ heEP
  have hSA:S≠A:=fun h=>Zk.mp hdisj hAPc (h ▸ hSQ)
  exact Qt hF (Zg _ hSQ) (Ze _ hAPc)
   hSA (hPc A hAPc).2.2 (heQ S hSQ) hsubA
 have hpack:Q_c.card+E_P.card≤(N-1).choose 2:=by
  calc Q_c.card+E_P.card=Eq.card+E_P.card:=by rw[hEq_card]
    _=(Eq∪E_P).card:=(Zq hEq_disj_EP).symm
    _≤(((Icc 1 N).erase c).powersetCard 2).card:=Zm (Zu hEq_sub hEP_sub)
    _=(N-1).choose 2:=by rw[card_powersetCard,card_erase_of_mem hc,Nat.card_Icc];simp
 have hpackR:(Q_c.card:ℝ)+(E_P.card:ℝ)≤(N:ℝ)^2/2:=by
  have h1:(Q_c.card:ℝ)+(E_P.card:ℝ)≤(((N-1).choose 2:ℕ):ℝ):=by exact_mod_cast hpack
  have h2:2*(N-1).choose 2≤ N^2:=by
   rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self (N-1)).two_dvd]
   calc (N-1)*(N-1-1)≤ N*N:=Nat.mul_le_mul (Nat.sub_le N 1) (by omega)
     _=N^2:=by ring
  have h2R:2*(((N-1).choose 2:ℕ):ℝ)≤(N:ℝ)^2:=by exact_mod_cast h2
  linarith
 linarith
def apStep (A:Zf ℕ):ℕ :=if h:A.Nonempty then (A.max' h-A.min' h)/(A.card-1) else 0
lemma Kf {A:Zf ℕ} {a d k:ℕ} (hk:2≤ k) (hd:1≤ d)
  (hX:∀ x,x∈A↔∃ i< k,x=a+i*d):apStep A=d:=by
 have hk1:1≤ k:=by omega
 have hne:A.Nonempty:=⟨a,(hX a).mpr ⟨0,by omega,by simp⟩⟩
 have hcard:A.card=k:=Qo hk1 (fun _=>hd) hX
 have hmm:=Wa hk1 (fun _=>hd) hX
 have hmin:A.min' hne=a:=le_antisymm (min'_le A a hmm.1)
  (le_min' A hne a (fun x hx=>(hmm.2.2 x hx).1))
 have hmax:A.max' hne=a+(k-1)*d:=le_antisymm
  (max'_le A hne _ (fun x hx=>(hmm.2.2 x hx).2))
  (le_max' A _ hmm.2.1)
 unfold apStep;rw[dif_pos hne,hmin,hmax,hcard]
 have hsub:a+(k-1)*d-a=(k-1)*d:=by omega
 rw[hsub,Nat.mul_div_cancel_left d (by omega:0< k-1)]
lemma Qg {N:ℕ} {A:Zf ℕ} (hsub:A⊆Icc 1 N) (hAP:IsAP A) (h2:2≤ A.card) :1≤ apStep A/\apStep A≤ N ∧
  ∃ a k,2≤ k/\A.card=k/\(∀ x,x∈A↔∃ i< k,x=a+i*apStep A):=by
 obtain⟨a,d,k,hk,hdk,hX⟩:=hAP;have hcard:A.card=k:=Qo hk hdk hX
 have hk2:2≤ k:=by omega
 have hd1:1≤ d:=hdk (by omega)
 have hst:apStep A=d:=Kf hk2 hd1 hX;have hmm:=Wa hk hdk hX;have ha1:=(Zb.mp (hsub hmm.1)).1;have hbN:=(Zb.mp (hsub hmm.2.1)).2
 have hdN:d≤ N:=by
  have:d≤(k-1)*d:=Nat.le_mul_of_pos_left d (by omega);omega
 rw[hst];exact⟨hd1,hdN,a,k,hk2,hcard,hX⟩
lemma W0 {N c:ℕ} {A:Zf ℕ} (hsub:A⊆Icc 1 N)
  (hAP:IsAP A) (h2:2≤ A.card) (hcA:c∈A) :
  ∃ u v:ℕ,u*apStep A< c/\c+v*apStep A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ u,x=c-i*apStep A)\/(∃ j≤ v,x=c+j*apStep A)):=by
 obtain⟨hd1,-,x₀,k,hk2,-,hX⟩:=Qg hsub hAP h2;set d:=apStep A;obtain⟨ic,hic,hic_eq⟩:=(hX c).mp hcA
 have hmin_ge1:1≤ x₀:=(Zb.mp (hsub ((hX x₀).mpr ⟨0,by omega,by simp⟩))).1
 have hmax_leN:x₀+(k-1)*d≤ N:=(Zb.mp (hsub ((hX _).mpr ⟨k-1,by omega,rfl⟩))).2
 refine⟨ic,k-1-ic,by omega,?_,fun x=>?_⟩
 ·have:ic*d+(k-1-ic)*d=(k-1)*d:=by rw[←Nat.add_mul];congr 1;omega
  omega
 ·rw[hX x];constructor
  ·rintro⟨i,hi,rfl⟩
   rcases le_total i ic with hle|hge
   ·left;refine⟨ic-i,by omega,?_⟩
    have:(ic-i)*d+i*d=ic*d:=by rw[←Nat.add_mul];congr 1;omega
    omega
   ·right;refine⟨i-ic,by omega,?_⟩
    have:ic*d+(i-ic)*d=i*d:=by rw[←Nat.add_mul];congr 1;omega
    omega
  ·rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
   ·refine⟨ic-i,by omega,?_⟩
    have:(ic-i)*d+i*d=ic*d:=by rw[←Nat.add_mul];congr 1;omega
    omega
   ·refine⟨ic+j,by omega,?_⟩
    rw[hic_eq,Nat.add_mul];omega
lemma Wv (N c q:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N) (hq:2≤ q)
  (P_c Q_c:Zf (Zf ℕ)) (B:Zf ℕ)
  (hF:Zt N (P_c∪Q_c))
  (hdisj:Disjoint P_c Q_c)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hB_sub:B⊆(Icc 1 N).erase c)
  (hB_mod:∀ x∈B,x % q≠c % q)
  (hPc_hit:∀ A∈P_c,(A∩B).Nonempty)
  (hQc_hit:∀ S∈Q_c,(S∩B).Nonempty) :
  (Q_c.card:ℝ)+(P_c.card:ℝ) ≤(1/2-1/(2*(q:ℝ)^2))*(N:ℝ)^2 +210*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hQ_sub:Zt N Q_c :=⟨(Zs (s₁:=P_c)).trans hF.1,fun S hS T hT hST =>
   hF.2 (Zc.mpr (Zg _ (Zc.mp hS)))
    (Zc.mpr (Zg _ (Zc.mp hT))) hST⟩
 set H:=Qa c B Q_c
 have hch:∀ S∈H,∃ e∈Qs c S,(e∩B).Nonempty:=fun S hS =>
  ((Qp c B Q_c S).mp hS).2
 let pick:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈H then (hch S hS).choose else ∅
 have hpick:∀ S∈H,pick S∈Qs c S/\(pick S∩B).Nonempty:=by intro S hS;simpa only [pick,dif_pos hS] using (hch S hS).choose_spec
 set EH:=H.image pick
 have hEH_card:EH.card=H.card:=by
  refine card_image_of_injOn fun S hS T hT heq=>?_
  by_contra hST;have hSQ:=((Qp c B Q_c S).mp (Zc.mp hS)).1;have hTQ:=((Qp c B Q_c T).mp (Zc.mp hT)).1;have hd:=W6 hF (Zg _ hSQ) (Zg _ hTQ) hST (hQc T hTQ).2;exact Zk.mp hd (hpick S (Zc.mp hS)).1 (heq ▸ (hpick T (Zc.mp hT)).1)
 have hEH_sub:EH⊆((Icc 1 N).erase c).powersetCard 2:=by intro e he;obtain⟨S,hS,rfl⟩:=Zi.mp he;have hSQ:=((Qp c B Q_c S).mp hS).1;exact Wd (Zy.mp (hF.1 (Zg _ hSQ))) (hpick S hS).1
 obtain⟨E_P,hEP_sub,hEP_ap,hEP_gcd,hPc_bd⟩:=Wx N c hN hc P_c
  (fun A hA=>Zy.mp (hF.1 (Ze _ hA))) hPc
 have hEH_disj_EP:Disjoint EH E_P:=by
  rw[Zk];intro e heH heP;obtain⟨S,hS,rfl⟩:=Zi.mp heH;have hSQ:=((Qp c B Q_c S).mp hS).1;obtain⟨A,hAPc,hsubA⟩:=hEP_ap _ heP
  have hSA:S≠A:=fun h=>Zk.mp hdisj hAPc (h ▸ hSQ)
  exact Qt hF (Zg _ hSQ) (Ze _ hAPc)
   hSA (hPc A hAPc).2.2 (hpick S hS).1 hsubA
 set Mq:=((Icc 1 N).erase c).filter (fun x=>x % q=c % q)
 have hMq_sub:Mq.powersetCard 2⊆((Icc 1 N).erase c).powersetCard 2 :=powersetCard_mono (Zl _ _)
 have hdisj_Mq:Disjoint (EH∪E_P) (Mq.powersetCard 2):=by
  rw[Zk];intro e heU heM;have heMsub:=(Zz.mp heM).1
  rcases Zd.mp heU with heH|heP
  ·obtain⟨S,hS,rfl⟩:=Zi.mp heH
   obtain⟨b,hb⟩:=(hpick S hS).2;obtain⟨hbe,hbB⟩:=Zn.mp hb;exact hB_mod b hbB (Za.mp (heMsub hbe)).2
  ·obtain⟨x,y,hxy_ne,hxy⟩:=card_eq_two.mp (Zz.mp heM).2
   obtain⟨A,hAPc,a,d,k,hk2,hd1,hAeq,hgcd⟩:=hEP_gcd e heP x y hxy hxy_ne
   have hxM:x % q=c % q:=(Za.mp (heMsub (by rw[hxy];simp))).2
   have hyM:y % q=c % q:=(Za.mp (heMsub (by rw[hxy];simp))).2
   have hqx:q ∣ max c x-min c x:=by
    rcases le_total c x with hle|hge
    ·rw[Yi hle,Yl hle];exact (Nat.modEq_iff_dvd' hle).mp hxM.symm
    ·rw[Yk hge,Yj hge];exact (Nat.modEq_iff_dvd' hge).mp hxM
   have hqy:q ∣ max c y-min c y:=by
    rcases le_total c y with hle|hge
    ·rw[Yi hle,Yl hle];exact (Nat.modEq_iff_dvd' hle).mp hyM.symm
    ·rw[Yk hge,Yj hge];exact (Nat.modEq_iff_dvd' hge).mp hyM
   have hqd:q ∣ d:=hgcd ▸ Nat.dvd_gcd hqx hqy;obtain⟨b,hb⟩:=hPc_hit A hAPc;obtain⟨hbA,hbB⟩:=Zn.mp hb;obtain⟨ic,-,hic_eq⟩:=(hAeq c).mp (hPc A hAPc).2.2;obtain⟨ib,-,hib_eq⟩:=(hAeq b).mp hbA;obtain⟨m,rfl⟩:=hqd
   have hmod:b % q=c % q:=by
    rw[hib_eq,hic_eq]
    have h1:(a+ib*(q*m)) % q=a % q:=by
     rw[show ib*(q*m)=q*(ib*m) by ring,Nat.add_mul_mod_self_left]
    have h2:(a+ic*(q*m)) % q=a % q:=by
     rw[show ic*(q*m)=q*(ic*m) by ring,Nat.add_mul_mod_self_left]
    exact h1.trans h2.symm
   exact hB_mod b hbB hmod
 have hpack:H.card+E_P.card+Mq.card.choose 2≤(N-1).choose 2:=by
  calc H.card+E_P.card+Mq.card.choose 2
      = (EH∪E_P).card+(Mq.powersetCard 2).card:=by rw[Zq hEH_disj_EP,hEH_card,card_powersetCard]
    _=((EH∪E_P)∪Mq.powersetCard 2).card:=(Zq hdisj_Mq).symm
    _≤(((Icc 1 N).erase c).powersetCard 2).card :=
        Zm (Zu (Zu hEH_sub hEP_sub) hMq_sub)
    _=(N-1).choose 2:=by rw[card_powersetCard,card_erase_of_mem hc,Nat.card_Icc];simp
 have hMq_lb:N/q≤ Mq.card+2:=by
  set r:=if c % q=0 then q else c % q
  have hr1:1≤ r:=by dsimp only[r];split_ifs <;> omega
  have hrq:r≤ q:=by dsimp only[r];split_ifs;exact le_rfl;exact le_of_lt (Nat.mod_lt c (by omega))
  have hrmod:r % q=c % q:=by dsimp only[r];split_ifs with h0;simp[h0];exact Nat.mod_mod c q
  let S0:=(Icc 1 N).filter (fun x=>x % q=c % q)
  have hS0_ge:N/q-1≤ S0.card:=by
   let f:ℕ->ℕ:=fun i=>i*q+r
   have hmaps:Set.MapsTo f (range (N/q-1):Set ℕ) (S0:Set ℕ):=by
    intro i hi;dsimp only[f];have hilt:i< N/q-1:=mem_range.mp (Zc.mp hi)
    refine Zc.mpr (Za.mpr ⟨Zb.mpr ⟨by omega,?_⟩,?_⟩)
    ·have h1:(i+1)*q≤(N/q)*q:=Yc q (by omega)
     have h2:(N/q)*q≤ N:=Nat.div_mul_le_self N q
     have h3:(i+1)*q=i*q+q:=by ring
     omega
    ·rw[Nat.mul_comm,Nat.mul_add_mod,hrmod]
   have hinj:Set.InjOn f (range (N/q-1):Set ℕ):=by
    intro i _ j _ heq;dsimp only[f] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega:0< q) (by omega)
   exact (by rw[card_range]:N/q-1=(range (N/q-1)).card).trans_le
    (card_le_card_of_injOn f hmaps hinj)
  have hS0_le:S0.card≤ Mq.card+1:=by
   have hsub:S0⊆insert c Mq:=by
    intro x hx
    by_cases hxc:x=c
    ·exact hxc ▸ mem_insert_self c Mq
    ·obtain⟨hxI,hxmod⟩:=Za.mp hx
     exact mem_insert_of_mem (Za.mpr ⟨Zw.mpr ⟨hxc,hxI⟩,hxmod⟩)
   exact (Zm hsub).trans (card_insert_le c Mq)
  omega
 have hMq_ch:(N:ℝ)^2/(2*(q:ℝ)^2)-4*(N:ℝ)≤((Mq.card.choose 2:ℕ):ℝ):=by
  have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0< q)
  have hq2:(2:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  by_cases hbig:4≤ N/q
  ·have hMq2:2≤ Mq.card:=by omega
   have hch2:2*Mq.card.choose 2=Mq.card*(Mq.card-1):=by rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self Mq.card).two_dvd]
   have hchR:2*((Mq.card.choose 2:ℕ):ℝ)=(Mq.card:ℝ)*((Mq.card:ℝ)-1):=by
    have h1:(2*Mq.card.choose 2:ℝ)=((Mq.card*(Mq.card-1):ℕ):ℝ):=by exact_mod_cast hch2
    rw[Nat.cast_mul,Nat.cast_sub (by omega:1≤ Mq.card),Nat.cast_one] at h1;exact h1
   have hdiv_lb:(N:ℝ)/(q:ℝ)-1≤((N/q:ℕ):ℝ):=by
    have h1:N<(N/q+1)*q:=by rw[mul_comm];exact Nat.lt_mul_div_succ N (by omega)
    have h1R:(N:ℝ)≤(((N/q:ℕ):ℝ)+1)*(q:ℝ):=by exact_mod_cast le_of_lt h1
    have:=(div_le_iff₀ hqpos).mpr h1R;linarith
   have hMq_R:(N:ℝ)/(q:ℝ)-3≤(Mq.card:ℝ):=by
    have:((N/q:ℕ):ℝ)≤(Mq.card:ℝ)+2:=by exact_mod_cast hMq_lb
    linarith
   have hNq4:(4:ℝ)≤(N:ℝ)/(q:ℝ):=by
    have h1:(4:ℝ)≤((N/q:ℕ):ℝ):=by exact_mod_cast hbig
    linarith[Nat.cast_div_le (m:=N) (n:=q) (α:=ℝ)]
   have hNq_le_N:(N:ℝ)/(q:ℝ)≤(N:ℝ):=div_le_self (Nat.cast_nonneg N) (by linarith)
   have hsq_eq:((N:ℝ)/(q:ℝ))^2=(N:ℝ)^2/(q:ℝ)^2:=div_pow _ _ 2
   have h2eq:(N:ℝ)^2/(2*(q:ℝ)^2)=((N:ℝ)/(q:ℝ))^2/2:=by rw[hsq_eq];ring
   rw[h2eq];nlinarith
  ·have hNq_lt:(N:ℝ)/(q:ℝ)≤4:=by
    have h1:N<4*q:=by
     have:N/q<4:=by omega
     have:=Nat.lt_mul_div_succ N (by omega:0< q)
     have h2:q*(N/q+1)≤ q*4:=Yd q (by omega)
     omega
    have h1R:(N:ℝ)≤4*(q:ℝ):=by exact_mod_cast le_of_lt h1
    exact (div_le_iff₀ hqpos).mpr h1R
   have hsq_le:(N:ℝ)^2/(2*(q:ℝ)^2)≤4*(N:ℝ):=by
    have h1:(N:ℝ)/(q:ℝ)≤(N:ℝ):=div_le_self (Nat.cast_nonneg N) (by linarith)
    have h2:(N:ℝ)^2/(2*(q:ℝ)^2)=((N:ℝ)/(q:ℝ))*((N:ℝ)/(q:ℝ))/2:=by ring
    rw[h2];nlinarith[div_nonneg (Nat.cast_nonneg (α:=ℝ) N) hqpos.le]
   have hnn:(0:ℝ)≤((Mq.card.choose 2:ℕ):ℝ):=Nat.cast_nonneg _;linarith
 have hN1_ch:(((N-1).choose 2:ℕ):ℝ)≤(N:ℝ)^2/2:=by
  have h2:2*(N-1).choose 2≤ N^2:=by
   rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self (N-1)).two_dvd]
   calc (N-1)*(N-1-1)≤ N*N:=Nat.mul_le_mul (Nat.sub_le N 1) (by omega)
     _=N^2:=by ring
  have h2R:2*(((N-1).choose 2:ℕ):ℝ)≤(N:ℝ)^2:=by exact_mod_cast h2
  linarith
 have hpackR:(H.card:ℝ)+(E_P.card:ℝ)+((Mq.card.choose 2:ℕ):ℝ)≤(((N-1).choose 2:ℕ):ℝ):=by exact_mod_cast hpack
 have hpartQ:(Q_c.card:ℝ)=(H.card:ℝ)+((Q_c \ H).card:ℝ):=by
  have h0:(Q_c \ H).card+H.card=Q_c.card:=Yb (Qx c B Q_c)
  have h1:Q_c.card=H.card+(Q_c \ H).card:=by omega
  exact_mod_cast h1
 have herr:=Qw N c hN Q_c B hQ_sub (fun S hS=>(hQc S hS).1)
  (fun S hS=>(hQc S hS).2) hB_sub hQc_hit
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 have hN_le_log:4*(N:ℝ)≤10*(N:ℝ)*(log (N:ℝ)+2)^2:=by
  have h1:(4:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith
  nlinarith[Nat.cast_nonneg (α:=ℝ) N]
 have hfrac:(1/2-1/(2*(q:ℝ)^2))*(N:ℝ)^2=(N:ℝ)^2/2-(N:ℝ)^2/(2*(q:ℝ)^2):=by ring
 linarith

end Szabo272
