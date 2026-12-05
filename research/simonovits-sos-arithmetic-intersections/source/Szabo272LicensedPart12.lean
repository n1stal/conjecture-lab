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
public import Szabo272LicensedPart11

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma X6 (N T:ℕ) (S:Zf ℕ) (hsub:S⊆Icc 1 N)
  (hT:∀ L∈Icc 1 N,L.divisors.card≤ T)
  (hm_ge:4*T*Qc S+8≤ S.card) :
  S.card*(S.card-1)*S.card≤24*(Qb S).card:=by
 set m:=S.card;set p:=Qc S
 have hm8:8≤ m:=by omega
 let OrdPairs:=(S ×ˢ S).filter (fun z=>z.1≠z.2)
 have hOrd:OrdPairs.card=m*(m-1):=by
  have hdiag:((S ×ˢ S).filter (fun z=>z.1=z.2)).card=m:=by
   refine card_bij (fun z _=>z.1) ?_ ?_ ?_
   ·intro z hz;exact (Zh.mp (Za.mp hz).1).1
   ·intro z hz w hw hzw
    have e1:=(Za.mp hz).2;have e2:=(Za.mp hw).2
    ext <;> omega
   ·intro x hx;exact⟨(x,x),Za.mpr ⟨Zh.mpr ⟨hx,hx⟩,rfl⟩,rfl⟩
  have hpart:=card_filter_add_card_filter_not (s:=S ×ˢ S) (p:=fun z=>z.1=z.2)
  have hcardS:S.card=m:=rfl;rw[hdiag,card_product,hcardS] at hpart
  have hmul:m*(m-1)+m=m*m:=by
   obtain⟨k,hk⟩:∃ k,m=k+1:=⟨m-1,by omega⟩
   rw[hk];simp only[Nat.add_sub_cancel];ring
  have heq:(S ×ˢ S).filter (fun z=>¬ (z.1=z.2))=OrdPairs:=rfl
  rw[heq] at hpart;omega
 let BadTriplesOrd:=OrdPairs.biUnion (fun z =>
  (S \ (((max z.1 z.2-min z.1 z.2).divisors.biUnion (fun δ=>Qf S z.1 δ))∪({z.1,z.2}:Zf ℕ))).image
   (fun v=>(z.1,z.2,v)))
 have hOrd_ge:m*(m-1)*(m/2)≤ BadTriplesOrd.card:=by
  rw[card_biUnion]
  ·calc m*(m-1)*(m/2)=∑ _z∈OrdPairs,(m/2):=by
          rw[Finset.sum_const,hOrd,smul_eq_mul]
      _≤∑ z∈OrdPairs,
            ((S \ (((max z.1 z.2-min z.1 z.2).divisors.biUnion (fun δ=>Qf S z.1 δ))∪{z.1,z.2})).image
              (fun v=>(z.1,z.2,v))).card:=by
          refine Finset.sum_le_sum fun z hz=>?_
          obtain⟨hSS,hne⟩:=Za.mp hz;obtain⟨hxS,huS⟩:=Zh.mp hSS;set diff:=max z.1 z.2-min z.1 z.2
          have hdiff_mem:diff∈Icc 1 N:=by
            have h1:=Zb.mp (hsub hxS);have h2:=Zb.mp (hsub huS)
            refine Zb.mpr ⟨?_,?_⟩
            · rcases lt_or_gt_of_ne hne with hlt|hgt
              · dsimp only[diff];rw[Yi hlt.le,Yl hlt.le];omega
              · dsimp only[diff];rw[Yk hgt.le,Yj hgt.le];omega
            · rcases le_total z.1 z.2 with hle|hge
              · dsimp only[diff];rw[Yi hle,Yl hle];omega
              · dsimp only[diff];rw[Yk hge,Yj hge];omega
          have hU_le:((diff.divisors.biUnion (fun δ=>Qf S z.1 δ))∪({z.1,z.2}:Zf ℕ)).card ≤ T*p+2:=by
            refine (Yh _ _).trans ?_
            have h2:({z.1,z.2}:Zf ℕ).card≤2:=(card_insert_le _ _).trans (by simp)
            have h1:(diff.divisors.biUnion (fun δ=>Qf S z.1 δ)).card≤ T*p:=by
              calc (diff.divisors.biUnion (fun δ=>Qf S z.1 δ)).card
                  ≤ ∑ δ∈diff.divisors,(Qf S z.1 δ).card:=card_biUnion_le
                _≤∑ _δ∈diff.divisors,p:=by
                    refine Finset.sum_le_sum fun δ hδ=>?_
                    have hδ_pos:0<δ:=Nat.pos_of_mem_divisors hδ;obtain⟨-,-,-,-,hmax⟩:=Wo S ⟨z.1,hxS⟩;exact hmax _ (Qz S z.1 δ) (Wh hδ_pos hxS)
                _=diff.divisors.card*p:=by rw[Finset.sum_const,smul_eq_mul]
                _≤ T*p:=Yc p (hT diff hdiff_mem)
            omega
          have hsdiff:m/2≤(S \ ((diff.divisors.biUnion (fun δ=>Qf S z.1 δ))∪{z.1,z.2})).card:=by
            have h1:(S \ ((diff.divisors.biUnion (fun δ=>Qf S z.1 δ))∪{z.1,z.2})).card +(S∩((diff.divisors.biUnion (fun δ=>Qf S z.1 δ))∪{z.1,z.2})).card=m :=card_sdiff_add_card_inter S _
            have h2:=Zm (Yg
              (s₁:=S) (s₂:=(diff.divisors.biUnion (fun δ=>Qf S z.1 δ))∪{z.1,z.2}))
            have hassoc:4*(T*p)=4*T*p:=by ring
            omega
          rw[card_image_of_injOn]
          · exact hsdiff
          · intro v₁ _ v₂ _ heq;exact congrArg (fun t=>t.2.2) heq
  ·intro z₁ _ z₂ _ hne
   simp only[Function.onFun];rw[Zk];intro t ht1 ht2;obtain⟨_,_,rfl⟩:=Zi.mp ht1;obtain⟨_,_,hpair⟩:=Zi.mp ht2
   exact hne (Prod.ext (congrArg Prod.fst hpair).symm (congrArg (fun w=>w.2.1) hpair).symm)
 have hOrd_le:BadTriplesOrd.card≤6*(Qb S).card:=by
  have hsubB:BadTriplesOrd⊆(Qb S).biUnion (fun t =>
    ((t ×ˢ (t ×ˢ t)).filter (fun w=>w.1≠w.2.1/\w.1≠w.2.2/\w.2.1≠w.2.2))):=by
   intro w hw;obtain⟨z,hz,hw_img⟩:=mem_biUnion.mp hw;obtain⟨v,hv',rfl⟩:=Zi.mp hw_img
   rcases z with ⟨x,u⟩
   obtain⟨hSS,hne_xu⟩:=Za.mp hz;obtain⟨hxS,huS⟩:=Zh.mp hSS;obtain⟨hvS,hvNotU⟩:=Ye.mp hv'
   have hne_vx:v≠x:=fun h=>hvNotU (Zg _ (by simp[h]))
   have hne_vu:v≠u:=fun h=>hvNotU (Zg _ (by simp[h]))
   have hbad:Qk S {x,u,v}:=by
    refine⟨?_,?_,?_⟩
    ·rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
     ·simp[hne_vu.symm]
     ·simp[hne_xu,hne_vx.symm]
    ·intro y hy;simp only[Zx,Zj] at hy
     rcases hy with rfl|rfl|rfl <;> assumption
    ·rintro A ⟨aA,δ,kA,hkA,hdA,hAeq⟩ hAS hsubA
     have hxA:x∈A:=hsubA (by simp)
     have huA:u∈A:=hsubA (by simp)
     have hvA:v∈A:=hsubA (by simp)
     have hkA2:2≤ kA:=by
      have h3:({x,u,v}:Zf ℕ).card≤ A.card:=Zm hsubA
      have hc3:({x,u,v}:Zf ℕ).card=3:=by
       rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
       ·simp[hne_vu.symm]
       ·simp[hne_xu,hne_vx.symm]
      rw[Qo hkA hdA hAeq] at h3;omega
     have hδ_pos:0<δ:=hdA (by omega)
     obtain⟨ix,-,hix⟩:=(hAeq x).mp hxA;obtain⟨iu,-,hiu⟩:=(hAeq u).mp huA
     have hδ_dvd:δ ∣ max x u-min x u:=by
      rcases lt_or_gt_of_ne hne_xu with hlt|hgt
      ·rw[Yi hlt.le,Yl hlt.le]
       have hidx:ix< iu:=Nat.lt_of_mul_lt_mul_right (by omega:ix*δ< iu*δ)
       refine⟨iu-ix,?_⟩
       rw[hix,hiu];have:aA+iu*δ-(aA+ix*δ)=(iu-ix)*δ:=by rw[Nat.sub_mul];omega
       rw[this,mul_comm]
      ·rw[Yk hgt.le,Yj hgt.le]
       have hidx:iu< ix:=Nat.lt_of_mul_lt_mul_right (by omega:iu*δ< ix*δ)
       refine⟨ix-iu,?_⟩
       rw[hix,hiu];have:aA+ix*δ-(aA+iu*δ)=(ix-iu)*δ:=by rw[Nat.sub_mul];omega
       rw[this,mul_comm]
     have hdiff_ne:max x u-min x u≠0:=by
      rcases lt_or_gt_of_ne hne_xu with hlt|hgt
      ·rw[Yi hlt.le,Yl hlt.le];omega
      ·rw[Yk hgt.le,Yj hgt.le];omega
     have hvR:v∈Qf S x δ:=Qv hAS hδ_pos hAeq hxA hvA
     exact hvNotU (Ze _ (mem_biUnion.mpr
      ⟨δ,Nat.mem_divisors.mpr ⟨hδ_dvd,hdiff_ne⟩,hvR⟩))
   refine mem_biUnion.mpr ⟨{x,u,v},(Qh S _).mpr hbad,?_⟩
   refine Za.mpr ⟨Zh.mpr ⟨by simp,Zh.mpr ⟨by simp,by simp⟩⟩,hne_xu,hne_vx.symm,hne_vu.symm⟩
  calc BadTriplesOrd.card
      ≤ ((Qb S).biUnion (fun t =>
          (t ×ˢ (t ×ˢ t)).filter (fun w=>w.1≠w.2.1/\w.1≠w.2.2/\w.2.1≠w.2.2))).card :=
        Zm hsubB
    _≤∑ t∈Qb S,
          ((t ×ˢ (t ×ˢ t)).filter (fun w=>w.1≠w.2.1/\w.1≠w.2.2/\w.2.1≠w.2.2)).card :=
        card_biUnion_le
    _≤∑ _t∈Qb S,6:=by
        refine Finset.sum_le_sum fun t ht=>?_
        have ht3:t.card=3:=((Qh S t).mp ht).1
        have hsub6:(t ×ˢ (t ×ˢ t)).filter (fun w=>w.1≠w.2.1/\w.1≠w.2.2/\w.2.1≠w.2.2) ⊆
            t.biUnion (fun a=>(t.erase a).biUnion (fun b =>
              ((t.erase a).erase b).image (fun c=>(a,b,c)))):=by
          intro ⟨a,b,c⟩ hw;obtain⟨hP',h1,h2,h3⟩:=Za.mp hw;obtain⟨ha,hbc⟩:=Zh.mp hP';obtain⟨hb,hc⟩:=Zh.mp hbc
          refine mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,Zw.mpr ⟨h1.symm,hb⟩,Zi.mpr ⟨c,Zw.mpr ⟨h3.symm,Zw.mpr ⟨h2.symm,hc⟩⟩,rfl⟩⟩⟩
        calc ((t ×ˢ (t ×ˢ t)).filter (fun w=>w.1≠w.2.1/\w.1≠w.2.2/\w.2.1≠w.2.2)).card
            ≤ (t.biUnion (fun a=>(t.erase a).biUnion (fun b =>
                ((t.erase a).erase b).image (fun c=>(a,b,c))))).card:=Zm hsub6
          _≤∑ a∈t,((t.erase a).biUnion (fun b =>
                ((t.erase a).erase b).image (fun c=>(a,b,c)))).card:=card_biUnion_le
          _≤∑ a∈t,2:=by
              refine Finset.sum_le_sum fun a ha=>?_
              calc ((t.erase a).biUnion (fun b=>((t.erase a).erase b).image (fun c=>(a,b,c)))).card
                  ≤ ∑ b∈t.erase a,(((t.erase a).erase b).image (fun c=>(a,b,c))).card :=card_biUnion_le
                _≤∑ b∈t.erase a,((t.erase a).erase b).card :=
                    Finset.sum_le_sum fun _ _=>card_image_le
                _=∑ _b∈t.erase a,1:=by
                    refine Finset.sum_congr rfl fun b hb=>?_
                    rw[card_erase_of_mem hb,card_erase_of_mem ha,ht3]
                _=2:=by rw[Finset.sum_const,card_erase_of_mem ha,ht3];rfl
          _=6:=by rw[Finset.sum_const,ht3];rfl
    _=6*(Qb S).card:=by rw[Finset.sum_const,smul_eq_mul,mul_comm]
 have hm_half:m≤4*(m/2):=by omega
 calc m*(m-1)*m≤ m*(m-1)*(4*(m/2)):=Yd _ hm_half
   _=4*(m*(m-1)*(m/2)):=by ring
   _≤4*(6*(Qb S).card):=Yd 4 (hOrd_ge.trans hOrd_le)
   _=24*(Qb S).card:=by ring
lemma X5 (N:ℕ) (S:Zf ℕ) (hsub:S⊆Icc 1 N)
  (hp_big:3000000≤ Qc S)
  (hrough:100*Qc S≤99*S.card)
  (hM_log:6*Nat.log 2 N*(Nat.log 2 (2*(Qc S/3))+1)≤ Qc S/3) :
  S.card*Qc S^2≤12000*(Nat.log 2 (2*N)+1)*(Qb S).card:=by
 set m:=S.card;set p:=Qc S;set M:=p/3
 have hM_big:1000000≤ M:=by omega
 obtain⟨P,hPS,⟨a,d,k,hk,hdk,hPeq⟩,hPcard,hPmax⟩:=Wo S (card_pos.mp (by omega))
 have hk_eq:k=p:=by rw[←Qo hk hdk hPeq,hPcard]
 subst hk_eq
 have hd_pos:0< d:=hdk (by omega)
 have hp_le_N:p≤ N:=by have h1:P.card≤(Icc 1 N).card:=Zm (hPS.trans hsub);rw[Nat.card_Icc] at h1;omega
 set Q:=S \ P
 have hQcard:Q.card=m-p:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 set PrimesM:=(Ioc M (2*M)).filter Nat.Prime;have hPrimesM:=Vq M hM_big
 have hper_y:∀ y∈Q,(p/4)*M≤6*(Nat.log 2 (2*M)+1) *((Qb S).filter (fun t=>y∈t/\t.erase y⊆P)).card:=by
  intro y hyQ;obtain⟨hyS,hyP⟩:=Ye.mp hyQ
  have hside_avoid :(∀ t< p/4,d % 2=0->a+t*d∉Qf S y (d/2)) ∨
    (∀ t,3*p/4≤ t->t< p->d % 2=0->a+t*d∉Qf S y (d/2)):=by
   by_contra hboth
   push Not at hboth
   obtain⟨⟨t₁,ht₁,hdeven,hmem1⟩,⟨t₂,ht₂lo,ht₂hi,-,hmem2⟩⟩:=hboth
   have hh_pos:0< d/2:=by omega
   have h2h:2*(d/2)=d:=by omega
   set R:=Qf S y (d/2);have hR_ap:IsAP R:=Wh hh_pos hyS;have hR_le:R.card≤ p:=hPmax R (Qz S y (d/2)) hR_ap;have h1:=(Qu S y (d/2) (a+t₁*d)).mp hmem1;have h2:=(Qu S y (d/2) (a+t₂*d)).mp hmem2
   have hmaps:Set.MapsTo (fun j=>a+t₁*d+j*(d/2))
     ((range (2*(t₂-t₁)+1):Zf ℕ):Set ℕ) (R:Set ℕ):=by
    intro j hj;have hjlt:=mem_range.mp (Zc.mp hj);rw[Zc,Qu S y (d/2)];have hlo:a+t₁*d≤ a+t₁*d+j*(d/2):=Nat.le_add_right _ _
    have hhi:a+t₁*d+j*(d/2)≤ a+t₂*d:=by
     have:j*(d/2)≤2*(t₂-t₁)*(d/2):=Yc _ (by omega)
     have:2*(t₂-t₁)*(d/2)=(t₂-t₁)*d:=by
      calc 2*(t₂-t₁)*(d/2)=(t₂-t₁)*(2*(d/2)):=by ring
        _=(t₂-t₁)*d:=by rw[h2h]
     have:(t₂-t₁)*d+t₁*d=t₂*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
    have hmod_pt:(a+t₁*d+j*(d/2)) % (d/2)=y % (d/2):=by rw[Nat.add_mul_mod_self_right];exact h1.2.1
    have hbetween_in:∀ z,min y (a+t₁*d+j*(d/2))≤ z->z≤ max y (a+t₁*d+j*(d/2)) →
      z % (d/2)=y % (d/2)->z∈S:=by
     intro z hzlo hzhi hzmod
     rcases le_total y (a+t₁*d+j*(d/2)) with hyle|hyge
     ·have hle1:min y (a+t₂*d)≤ z:=by
       rw[Yl (hyle.trans hhi)];rw[Yl hyle] at hzlo;exact hzlo
      have hle2:z≤ max y (a+t₂*d):=by rw[Yi (hyle.trans hhi)];rw[Yi hyle] at hzhi;exact hzhi.trans hhi
      exact h2.2.2 z hle1 hle2 hzmod
     ·have hle1:min y (a+t₁*d)≤ z:=by
       rw[Yj (hlo.trans hyge)];rw[Yj hyge] at hzlo;exact hlo.trans hzlo
      have hle2:z≤ max y (a+t₁*d):=by rw[Yk (hlo.trans hyge)];rw[Yk hyge] at hzhi;exact hzhi
      exact h1.2.2 z hle1 hle2 hzmod
    exact⟨hbetween_in _ (Yq _ _) (Yn _ _) hmod_pt,hmod_pt,hbetween_in⟩
   have hinj:Set.InjOn (fun j=>a+t₁*d+j*(d/2))
     ((range (2*(t₂-t₁)+1):Zf ℕ):Set ℕ):=by
    intro j₁ _ j₂ _ heq;dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hh_pos (by omega)
   have hcardR:=card_le_card_of_injOn _ hmaps hinj;rw[card_range] at hcardR;omega
  have hbuild:∀ (IndexSet:Zf ℕ) (goRight:Bool),p/4≤ IndexSet.card →
    (∀ t∈IndexSet,t< p) →
    (∀ t∈IndexSet,d % 2=0->a+t*d∉Qf S y (d/2)) →
    (∀ t∈IndexSet,∀ q∈PrimesM,if goRight then t+q< p else q≤ t) →
    (p/4)*M≤6*(Nat.log 2 (2*M)+1) *((Qb S).filter (fun t=>y∈t/\t.erase y⊆P)).card:=by
   intro IndexSet goRight hIcard hIlt hIavoid hIbound
   let GoodTQ:=IndexSet.biUnion (fun t =>
    (PrimesM.filter (fun q=>¬ (q ∣ max y (a+t*d)-min y (a+t*d)))).image (fun q=>(t,q)))
   have hGoodTQ_ge:6*(Nat.log 2 (2*M)+1)*GoodTQ.card≥(p/4)*M:=by
    have hcardG:GoodTQ.card=∑ t∈IndexSet,(PrimesM.filter (fun q=>¬ (q ∣ max y (a+t*d)-min y (a+t*d)))).card:=by
     rw[card_biUnion]
     ·refine Finset.sum_congr rfl fun t _=>card_image_of_injOn fun q₁ _ q₂ _ h=>congrArg Prod.snd h
     ·intro t₁ _ t₂ _ hne
      simp only[Function.onFun];rw[Zk];intro z hz1 hz2;obtain⟨_,_,rfl⟩:=Zi.mp hz1;obtain⟨_,_,hpair⟩:=Zi.mp hz2;exact hne (congrArg Prod.fst hpair).symm
    have hper_t:∀ t∈IndexSet,M≤6*(Nat.log 2 (2*M)+1) *(PrimesM.filter (fun q=>¬ (q ∣ max y (a+t*d)-min y (a+t*d)))).card:=by
     intro t ht;set diff:=max y (a+t*d)-min y (a+t*d)
     have hne_yt:y≠a+t*d:=fun h=>hyP (h ▸ (hPeq _).mpr ⟨t,hIlt t ht,rfl⟩)
     have hdiff_pos:1≤ diff:=by
      rcases lt_or_gt_of_ne hne_yt with hlt|hgt
      ·rw[show diff=a+t*d-y from by simp[diff,Yi hlt.le,Yl hlt.le]];omega
      ·rw[show diff=y-(a+t*d) from by simp[diff,Yk hgt.le,Yj hgt.le]];omega
     have hdiff_le:diff≤ N:=by
      have hy1:=Zb.mp (hsub hyS);have ht1:=Zb.mp (hsub (hPS ((hPeq _).mpr ⟨t,hIlt t ht,rfl⟩)))
      rcases le_total y (a+t*d) with hle|hge
      ·rw[show diff=a+t*d-y from by simp[diff,Yi hle,Yl hle]];omega
      ·rw[show diff=y-(a+t*d) from by simp[diff,Yk hge,Yj hge]];omega
     have hdiv_card:(PrimesM.filter (fun q=>q ∣ diff)).card≤ Nat.log 2 N:=by
      have hsubP:PrimesM.filter (fun q=>q ∣ diff)⊆diff.primeFactors:=by
       intro q hq;obtain⟨hqM,hqd⟩:=Za.mp hq
       exact Nat.mem_primeFactors.mpr ⟨(Za.mp hqM).2,hqd,by omega⟩
      exact (Zm hsubP).trans ((X1 diff hdiff_pos).trans
       (Nat.log_mono_right hdiff_le))
     have hpart:=card_filter_add_card_filter_not (s:=PrimesM) (p:=fun q=>q ∣ diff)
     have h1:PrimesM.card≤(PrimesM.filter (fun q=>¬ (q ∣ diff))).card+Nat.log 2 N:=by omega
     have hstep:M≤3*(Nat.log 2 (2*M)+1)*(PrimesM.filter (fun q=>¬ (q ∣ diff))).card +3*Nat.log 2 N*(Nat.log 2 (2*M)+1):=by
      calc M≤3*PrimesM.card*(Nat.log 2 (2*M)+1):=hPrimesM
        _≤3*((PrimesM.filter (fun q=>¬ (q ∣ diff))).card+Nat.log 2 N)*(Nat.log 2 (2*M)+1) :=
            Yc _ (Yd 3 h1)
        _=3*(Nat.log 2 (2*M)+1)*(PrimesM.filter (fun q=>¬ (q ∣ diff))).card +
            3*Nat.log 2 N*(Nat.log 2 (2*M)+1):=by ring
     have h2log:2*(3*Nat.log 2 N*(Nat.log 2 (2*M)+1))≤ M:=by
      have heq6:2*(3*Nat.log 2 N*(Nat.log 2 (2*M)+1)) =6*Nat.log 2 N*(Nat.log 2 (2*M)+1):=by ring
      rw[heq6];exact hM_log
     have h2lhs:2*(3*(Nat.log 2 (2*M)+1)*(PrimesM.filter (fun q=>¬ (q ∣ diff))).card) =6*(Nat.log 2 (2*M)+1)*(PrimesM.filter (fun q=>¬ (q ∣ diff))).card:=by ring
     omega
    calc (p/4)*M≤ IndexSet.card*M:=Yc M hIcard
      _=∑ _t∈IndexSet,M:=by rw[Finset.sum_const,smul_eq_mul]
      _≤∑ t∈IndexSet,6*(Nat.log 2 (2*M)+1) *
            (PrimesM.filter (fun q=>¬ (q ∣ max y (a+t*d)-min y (a+t*d)))).card :=
          Finset.sum_le_sum hper_t
      _=6*(Nat.log 2 (2*M)+1)*GoodTQ.card:=by rw[hcardG,Finset.mul_sum]
   let mkTriple:ℕ × ℕ->Zf ℕ:=fun z =>
    {y,a+z.1*d,a+(if goRight then z.1+z.2 else z.1-z.2)*d}
   have hmaps:Set.MapsTo mkTriple (GoodTQ:Set (ℕ × ℕ))
     (((Qb S).filter (fun t=>y∈t/\t.erase y⊆P)):Set (Zf ℕ)):=by
    intro z hztq;obtain⟨t,ht',hzimg⟩:=mem_biUnion.mp (Zc.mp hztq);obtain⟨q,hq',rfl⟩:=Zi.mp hzimg;obtain⟨hqM,hqndvd⟩:=Za.mp hq';obtain⟨hqIoc,hqpr⟩:=Za.mp hqM;obtain⟨hqlo,hqhi⟩:=mem_Ioc.mp hqIoc
    set sIdx:=if goRight then t+q else t-q
    have hsIdx_lt:sIdx< p:=by
     have hb:=hIbound t ht' q hqM
     cases goRight <;> simp only[sIdx,Bool.false_eq_true,↓reduceIte] at hb ⊢
     ·have:=hIlt t ht';omega
     ·exact hb
    have htP:a+t*d∈P:=(hPeq _).mpr ⟨t,hIlt t ht',rfl⟩;have hsP:a+sIdx*d∈P:=(hPeq _).mpr ⟨sIdx,hsIdx_lt,rfl⟩
    have hgap_ts:max (a+t*d) (a+sIdx*d)-min (a+t*d) (a+sIdx*d)=q*d:=by
     have hb:=hIbound t ht' q hqM
     cases goRight <;> simp only[sIdx,Bool.false_eq_true,↓reduceIte] at hb ⊢
     ·have hle:(t-q)*d≤ t*d:=Yc d (Nat.sub_le t q)
      rw[Yk (Nat.add_le_add_left hle a),Yj (Nat.add_le_add_left hle a)]
      have:(t-q)*d+q*d=t*d:=by rw[←Nat.add_mul];congr 1;omega
      omega
     ·have hle:t*d≤(t+q)*d:=Yc d (Nat.le_add_right t q)
      rw[Yi (Nat.add_le_add_left hle a),Yl (Nat.add_le_add_left hle a)];rw[Nat.add_mul];omega
    have hne_yt:y≠a+t*d:=fun h=>hyP (h ▸ htP)
    have hne_ys:y≠a+sIdx*d:=fun h=>hyP (h ▸ hsP)
    have hne_ts:a+t*d≠a+sIdx*d:=by
     have hpos:0< q*d:=Nat.mul_pos (by omega) hd_pos
     intro h;rw[h,max_self,min_self,Nat.sub_self] at hgap_ts;omega
    have hbad:Qk S {y,a+t*d,a+sIdx*d}:=by
     refine⟨?_,?_,?_⟩
     ·rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
      ·exact Finset.notMem_singleton.mpr hne_ts
      ·simp[hne_yt,hne_ys]
     ·intro x hx;simp only[Zx,Zj] at hx
      rcases hx with rfl|rfl|rfl
      ·exact hyS
      ·exact hPS htP
      ·exact hPS hsP
     ·rintro A ⟨aA,δ,kA,hkA,hdA,hAeq⟩ hAS hsubA
      have hyA:y∈A:=hsubA (by simp)
      have htA:a+t*d∈A:=hsubA (by simp)
      have hsA:a+sIdx*d∈A:=hsubA (by simp)
      have hkA2:2≤ kA:=by
       have h3:({y,a+t*d,a+sIdx*d}:Zf ℕ).card≤ A.card:=Zm hsubA
       have hc3:({y,a+t*d,a+sIdx*d}:Zf ℕ).card=3:=by
        rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
        ·exact Finset.notMem_singleton.mpr hne_ts
        ·simp[hne_yt,hne_ys]
       rw[Qo hkA hdA hAeq] at h3;omega
      have hδ_pos:0<δ:=hdA (by omega)
      obtain⟨iy,-,hiy⟩:=(hAeq y).mp hyA;obtain⟨it,-,hit⟩:=(hAeq (a+t*d)).mp htA;obtain⟨is_,-,his⟩:=(hAeq (a+sIdx*d)).mp hsA
      have hδ_qd:δ ∣ q*d:=by
       rw[←hgap_ts]
       rcases lt_or_gt_of_ne hne_ts with hlt|hgt
       ·rw[Yi hlt.le,Yl hlt.le]
        have hidx:it< is_:=Nat.lt_of_mul_lt_mul_right (by omega:it*δ< is_*δ)
        refine⟨is_-it,?_⟩
        rw[hit,his];have:aA+is_*δ-(aA+it*δ)=(is_-it)*δ:=by rw[Nat.sub_mul];omega
        rw[this,mul_comm]
       ·rw[Yk hgt.le,Yj hgt.le]
        have hidx:is_< it:=Nat.lt_of_mul_lt_mul_right (by omega:is_*δ< it*δ)
        refine⟨it-is_,?_⟩
        rw[hit,his];have:aA+it*δ-(aA+is_*δ)=(it-is_)*δ:=by rw[Nat.sub_mul];omega
        rw[this,mul_comm]
      have hδ_yt:δ ∣ max y (a+t*d)-min y (a+t*d):=by
       rcases lt_or_gt_of_ne hne_yt with hlt|hgt
       ·rw[Yi hlt.le,Yl hlt.le]
        have hidx:iy< it:=Nat.lt_of_mul_lt_mul_right (by omega:iy*δ< it*δ)
        refine⟨it-iy,?_⟩
        rw[hiy,hit];have:aA+it*δ-(aA+iy*δ)=(it-iy)*δ:=by rw[Nat.sub_mul];omega
        rw[this,mul_comm]
       ·rw[Yk hgt.le,Yj hgt.le]
        have hidx:it< iy:=Nat.lt_of_mul_lt_mul_right (by omega:it*δ< iy*δ)
        refine⟨iy-it,?_⟩
        rw[hiy,hit];have:aA+iy*δ-(aA+it*δ)=(iy-it)*δ:=by rw[Nat.sub_mul];omega
        rw[this,mul_comm]
      by_cases hδd:δ ∣ d
      ·obtain⟨c,hc⟩:=hδd
       have hc_pos:0< c:=by
        rcases Nat.eq_zero_or_pos c with rfl|hpos
        ·omega
        ·exact hpos
       rcases lt_or_ge c 3 with hclt3|hcge3
       ·rcases show c=1\/c=2 by omega with rfl|rfl
        ·rw[mul_one] at hc;subst hc
         have hAsubR:=Qv hAS hd_pos hAeq htA;have hPsubR:=Qv hPS hd_pos hPeq htP
         have hcard_gt:p+1≤(Qf S (a+t*d) d).card:=by have h1:=Zm (insert_subset_iff.mpr ⟨hAsubR hyA,hPsubR⟩);rw[card_insert_of_notMem hyP,hPcard] at h1;exact h1
         have hle:=hPmax _ (Qz _ _ _) (Wh hd_pos (hPS htP));omega
        ·have hdeven:d % 2=0:=by omega
         have hδhalf:δ=d/2:=by omega
         subst hδhalf;exact hIavoid t ht' hdeven (Qv hAS hδ_pos hAeq hyA htA)
       ·
        have hspan:q*c≤ max it is_-min it is_:=by
         have hdiffA:(max it is_-min it is_)*δ=q*d:=by
          rw[←hgap_ts]
          rcases lt_or_gt_of_ne hne_ts with hlt|hgt
          ·rw[Yi hlt.le,Yl hlt.le]
           have hidx:it< is_:=Nat.lt_of_mul_lt_mul_right (by omega:it*δ< is_*δ)
           rw[Yi hidx.le,Yl hidx.le,hit,his,Nat.sub_mul];omega
          ·rw[Yk hgt.le,Yj hgt.le]
           have hidx:is_< it:=Nat.lt_of_mul_lt_mul_right (by omega:is_*δ< it*δ)
           rw[Yk hidx.le,Yj hidx.le,hit,his,Nat.sub_mul];omega
         have heqc:(max it is_-min it is_)*δ=(q*c)*δ:=by rw[hdiffA,hc];ring
         exact le_of_eq (Nat.eq_of_mul_eq_mul_right hδ_pos heqc).symm
        have hA_card:A.card=kA:=Qo hkA hdA hAeq;have hA_le:kA≤ p:=hA_card ▸ hPmax A hAS ⟨aA,δ,kA,hkA,hdA,hAeq⟩
        have hmax_lt:max it is_< kA:=by
         obtain⟨it',hit',heq1⟩:=(hAeq (a+t*d)).mp htA;obtain⟨is',his',heq2⟩:=(hAeq (a+sIdx*d)).mp hsA
         have e1:it=it':=Nat.eq_of_mul_eq_mul_right hδ_pos (by omega)
         have e2:is_=is':=Nat.eq_of_mul_eq_mul_right hδ_pos (by omega)
         rw[e1,e2];exact max_lt hit' his'
        have h3q:3*(M+1)≤ q*c:=by
         calc 3*(M+1)≤ c*q:=Nat.mul_le_mul hcge3 (by omega)
           _=q*c:=mul_comm c q
        omega
      ·
       set h:=Nat.gcd d δ;have hh_pos:0< h:=Nat.gcd_pos_of_pos_left δ hd_pos;set δ':=δ/h;have hδ'h:δ'*h=δ:=Nat.div_mul_cancel (Nat.gcd_dvd_right d δ);have hdh:(d/h)*h=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d δ)
       have hδ'2:2≤δ':=by
        by_contra hlt2;have hlt2':δ'<2:=Nat.lt_of_not_ge hlt2
        rcases Nat.eq_zero_or_pos δ' with h0|hpos
        ·rw[h0] at hδ'h;omega
        ·have h1:δ'=1:=le_antisymm (Nat.lt_succ_iff.mp hlt2') hpos
         rw[h1,one_mul] at hδ'h;exact hδd (hδ'h ▸ Nat.gcd_dvd_left d δ)
       have hcop:Nat.Coprime δ' (d/h):=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hh_pos
       have hδ'_q:δ' ∣ q:=by
        obtain⟨u,hu⟩:=hδ_qd
        have hdvd1:δ' ∣ q*(d/h):=⟨u,Nat.eq_of_mul_eq_mul_right hh_pos (by
         calc (q*(d/h))*h=q*((d/h)*h):=by ring
           _=q*d:=by rw[hdh]
           _=δ*u:=hu
           _=(δ'*h)*u:=by rw[←hδ'h]
           _=(δ'*u)*h:=by ring)⟩
        exact hcop.dvd_of_dvd_mul_right hdvd1
       have hδ'_eq_q:δ'=q:=(hqpr.eq_one_or_self_of_dvd δ' hδ'_q).resolve_left (by omega)
       have hq_dvd_δ:q ∣ δ:=⟨h,by rw[←hδ'_eq_q,hδ'h]⟩
       exact hqndvd (hq_dvd_δ.trans hδ_yt)
    refine Zc.mpr (Za.mpr ⟨(Qh S _).mpr hbad,by simp[mkTriple],?_⟩)
    intro x hx;obtain⟨hxy,hxin⟩:=Zw.mp hx;simp only[mkTriple,Zx,Zj] at hxin
    rcases hxin with rfl|rfl|rfl
    ·exact absurd rfl hxy
    ·exact htP
    ·exact hsP
   have hinj:Set.InjOn mkTriple (GoodTQ:Set (ℕ × ℕ)):=by
    intro z₁ h1 z₂ h2 heq;obtain⟨t₁,ht₁',hz1⟩:=mem_biUnion.mp (Zc.mp h1);obtain⟨q₁,hq₁',rfl⟩:=Zi.mp hz1;obtain⟨t₂,ht₂',hz2⟩:=mem_biUnion.mp (Zc.mp h2);obtain⟨q₂,hq₂',rfl⟩:=Zi.mp hz2;have hq1M:=(Za.mp hq₁').1;have hq2M:=(Za.mp hq₂').1
    have hq1pos:0< q₁:=by have:=(mem_Ioc.mp (Za.mp hq1M).1).1;omega
    have hq2pos:0< q₂:=by have:=(mem_Ioc.mp (Za.mp hq2M).1).1;omega
    have hb1:=hIbound t₁ ht₁' q₁ hq1M;have hb2:=hIbound t₂ ht₂' q₂ hq2M
    have hny1:y∉({a+t₁*d,a+(if goRight then t₁+q₁ else t₁-q₁)*d}:Zf ℕ):=by
     simp only[Zx,Zj,not_or]
     refine⟨fun h=>hyP (h ▸ (hPeq _).mpr ⟨t₁,hIlt t₁ ht₁',rfl⟩),fun h=>hyP (h ▸ (hPeq _).mpr ⟨_,?_,rfl⟩)⟩
     cases goRight <;> simp only[Bool.false_eq_true,↓reduceIte] at hb1 ⊢
     ·have:=hIlt t₁ ht₁';omega
     ·exact hb1
    have hny2:y∉({a+t₂*d,a+(if goRight then t₂+q₂ else t₂-q₂)*d}:Zf ℕ):=by
     simp only[Zx,Zj,not_or]
     refine⟨fun h=>hyP (h ▸ (hPeq _).mpr ⟨t₂,hIlt t₂ ht₂',rfl⟩),fun h=>hyP (h ▸ (hPeq _).mpr ⟨_,?_,rfl⟩)⟩
     cases goRight <;> simp only[Bool.false_eq_true,↓reduceIte] at hb2 ⊢
     ·have:=hIlt t₂ ht₂';omega
     ·exact hb2
    have herase:({a+t₁*d,a+(if goRight then t₁+q₁ else t₁-q₁)*d}:Zf ℕ) ={a+t₂*d,a+(if goRight then t₂+q₂ else t₂-q₂)*d}:=by
     have h0:=congrArg (fun s=>erase s y) heq
     dsimp only[mkTriple] at h0;rw[erase_insert hny1,erase_insert hny2] at h0;exact h0
    have h1m:a+t₁*d∈({a+t₂*d,a+(if goRight then t₂+q₂ else t₂-q₂)*d}:Zf ℕ):=by rw[←herase];simp
    have h2m:a+t₂*d∈({a+t₁*d,a+(if goRight then t₁+q₁ else t₁-q₁)*d}:Zf ℕ):=by rw[herase];simp
    have h3m:a+(if goRight then t₁+q₁ else t₁-q₁)*d ∈
      ({a+t₂*d,a+(if goRight then t₂+q₂ else t₂-q₂)*d}:Zf ℕ):=by
     rw[←herase];simp
    have h4m:a+(if goRight then t₂+q₂ else t₂-q₂)*d ∈
      ({a+t₁*d,a+(if goRight then t₁+q₁ else t₁-q₁)*d}:Zf ℕ):=by
     rw[herase];simp
    simp only[Zx,Zj] at h1m h2m h3m h4m
    cases goRight
    ·simp only[Bool.false_eq_true,↓reduceIte] at hb1 hb2 h1m h2m h3m h4m
     have hlt1:a+(t₁-q₁)*d< a+t₁*d:=by
      have:=Nat.mul_lt_mul_of_pos_right (by omega:t₁-q₁< t₁) hd_pos;omega
     have hlt2:a+(t₂-q₂)*d< a+t₂*d:=by
      have:=Nat.mul_lt_mul_of_pos_right (by omega:t₂-q₂< t₂) hd_pos;omega
     have et:t₁=t₂:=Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
     have es:t₁-q₁=t₂-q₂:=Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
     ext <;> dsimp <;> omega
    ·simp only[↓reduceIte] at hb1 hb2 h1m h2m h3m h4m
     have hlt1:a+t₁*d< a+(t₁+q₁)*d:=by
      have:=Nat.mul_lt_mul_of_pos_right (by omega:t₁< t₁+q₁) hd_pos;omega
     have hlt2:a+t₂*d< a+(t₂+q₂)*d:=by
      have:=Nat.mul_lt_mul_of_pos_right (by omega:t₂< t₂+q₂) hd_pos;omega
     have et:t₁=t₂:=Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
     have es:t₁+q₁=t₂+q₂:=Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
     ext <;> dsimp <;> omega
   have hcard_le:=card_le_card_of_injOn mkTriple hmaps hinj;exact hGoodTQ_ge.trans (Yd _ hcard_le)
  rcases hside_avoid with hR|hL
  ·refine hbuild (range (p/4)) true (by rw[card_range])
    (fun t ht=>by rw[mem_range] at ht;omega)
    (fun t ht=>hR t (mem_range.mp ht)) ?_
   intro t ht q hqM;have htlt:=mem_range.mp ht;have hqhi:=(mem_Ioc.mp (Za.mp hqM).1).2;simp only[↓reduceIte];omega
  ·refine hbuild (Ico (3*p/4) p) false (by rw[Nat.card_Ico];omega)
    (fun t ht=>(mem_Ico.mp ht).2)
    (fun t ht=>hL t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2) ?_
   intro t ht q hqM;have htlo:=(mem_Ico.mp ht).1;have hqhi:=(mem_Ioc.mp (Za.mp hqM).1).2;simp only[Bool.false_eq_true,↓reduceIte];omega
 have hdisj:Set.PairwiseDisjoint (Q:Set ℕ)
   (fun y=>(Qb S).filter (fun t=>y∈t/\t.erase y⊆P)):=by
  intro y₁ hy₁ y₂ hy₂ hne;simp only[Function.onFun];rw[Zk];intro t ht1 ht2;have h1:=(Za.mp ht1).2;have h2:=(Za.mp ht2).2;have hy2P:y₂∉P:=(Ye.mp (Zc.mp hy₂)).2;exact hy2P (h1.2 (Zw.mpr ⟨hne.symm,h2.1⟩))
 have hsub_bt:Q.biUnion (fun y=>(Qb S).filter (fun t=>y∈t/\t.erase y⊆P))⊆Qb S:=by intro t ht;obtain⟨y,-,hty⟩:=mem_biUnion.mp ht;exact (Za.mp hty).1
 have hsum:(m-p)*((p/4)*M)≤6*(Nat.log 2 (2*M)+1)*(Qb S).card:=by
  calc (m-p)*((p/4)*M)=∑ _y∈Q,(p/4)*M:=by rw[Finset.sum_const,hQcard,smul_eq_mul]
    _≤∑ y∈Q,6*(Nat.log 2 (2*M)+1) *
          ((Qb S).filter (fun t=>y∈t/\t.erase y⊆P)).card:=Finset.sum_le_sum hper_y
    _=6*(Nat.log 2 (2*M)+1) *
          (Q.biUnion (fun y=>(Qb S).filter (fun t=>y∈t/\t.erase y⊆P))).card:=by
        rw[←Finset.mul_sum,card_biUnion hdisj]
    _≤6*(Nat.log 2 (2*M)+1)*(Qb S).card :=
        Yd _ (Zm hsub_bt)
 have hlog_mono:Nat.log 2 (2*M)≤ Nat.log 2 (2*N):=Nat.log_mono_right (by omega)
 have hp1:p≤5*(p/4):=by omega
 have hp2:p≤4*M:=by omega
 have hmp:m≤100*(m-p):=by omega
 calc m*p^2=m*(p*p):=by ring
   _≤(100*(m-p))*((5*(p/4))*(4*M)) :=
       Nat.mul_le_mul hmp (Nat.mul_le_mul hp1 hp2)
   _=2000*((m-p)*((p/4)*M)):=by ring
   _≤2000*(6*(Nat.log 2 (2*M)+1)*(Qb S).card):=Yd 2000 hsum
   _=12000*(Nat.log 2 (2*M)+1)*(Qb S).card:=by ring
   _≤12000*(Nat.log 2 (2*N)+1)*(Qb S).card :=
       Yc _ (Yd 12000 (Nat.add_le_add_right hlog_mono 1))

end Szabo272
