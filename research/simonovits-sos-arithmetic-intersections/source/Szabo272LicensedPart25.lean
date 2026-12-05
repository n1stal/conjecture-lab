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
public import Szabo272LicensedPart24

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Kc (N c m₁ h_nat:ℕ) (hN:1≤ N) (hcN:c≤ N) (hh_le_c:h_nat≤ c) :
  let beta:ℝ:=(c:ℝ)/(N:ℝ)
  let y:ℝ:=1-beta
  let m1:ℝ:=(m₁:ℝ)/(N:ℝ)
  let h:ℝ:=(h_nat:ℝ)/(N:ℝ)
  h*y+(if m₁≤ h_nat/\m₁≤ c-h_nat then h*(beta-h)-m1^2/2
     else if h_nat≤ m₁/\m₁≤ c-h_nat then h*(beta-m1)-h^2/2
     else if m₁≤ h_nat/\c-h_nat≤ m₁ then (beta-h)*(beta-m1)-(beta-h)^2/2
     else (max 0 (beta-m1))^2/2) ≤
   max (max (if 2*m1≤ beta then 1/4-m1^2/2 else 0)
        (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
     (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
        (m1*y+(max 0 (1-y-m1))^2/2)):=by
 intro beta y m1 h
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hbeta_le1:beta≤1:=(div_le_one hN_pos).mpr (by exact_mod_cast hcN)
 have hh_le_beta:h≤ beta:=div_le_div_of_nonneg_right (by exact_mod_cast hh_le_c) hN_pos.le
 have hy_nn:0≤ y:=by dsimp only[y];linarith
 set M:=max (max (if 2*m1≤ beta then 1/4-m1^2/2 else 0)
          (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
        (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
          (m1*y+(max 0 (1-y-m1))^2/2))
 change h*y+_≤ M
 split_ifs with hC1 hC2 hC3
 ·have h2m:2*m1≤ beta:=by
   have:2*m₁≤ c:=by omega
   have h1:(2*m₁:ℝ)≤(c:ℝ):=by exact_mod_cast this
   dsimp only[m1,beta];rw[←mul_div_assoc];exact div_le_div_of_nonneg_right h1 hN_pos.le
  have h1:h*y+(h*(beta-h)-m1^2/2)≤1/4-m1^2/2:=by
   have:y+beta=1:=by dsimp only[y];ring
   nlinarith[sq_nonneg (h-1/2)]
  have h2:(if 2*m1≤ beta then 1/4-m1^2/2 else 0)=1/4-m1^2/2:=if_pos h2m
  exact (h1.trans (le_of_eq h2.symm)).trans ((Ym _ _).trans (Ym _ _))
 ·have hh_le_m1:h≤ m1:=div_le_div_of_nonneg_right (by exact_mod_cast hC2.1) hN_pos.le
  have h1:h*y+(h*(beta-m1)-h^2/2)=h*(1-m1)-h^2/2:=by dsimp only[y];ring
  rw[h1]
  have h2:h*(1-m1)-h^2/2≤ if 1/2≤ m1 then (1-m1)^2/2 else 1/6:=by
   split_ifs with hm
   ·nlinarith[sq_nonneg (h-(1-m1))]
   ·have hle:h*(1-m1)-h^2/2≤ m1*(1-m1)-m1^2/2:=by
     have:(m1*(1-m1)-m1^2/2)-(h*(1-m1)-h^2/2)=(m1-h)*(1-m1-(m1+h)/2):=by ring
     nlinarith
    nlinarith[sq_nonneg (m1-1/3)]
  exact h2.trans ((Yn _ _).trans (Ym _ _))
 ·set t:=beta-h
  have h1:h*y+(t*(beta-m1)-t^2/2)=y*(1-y)+t*(1-2*y-m1)-t^2/2:=by dsimp only[t,y];ring
  rw[h1]
  have h2:t*(1-2*y-m1)-t^2/2≤(max 0 (1-2*y-m1))^2/2:=by
   have ht_nn:0≤ t:=by dsimp only[t];linarith
   have hle:t*(1-2*y-m1)≤ t*max 0 (1-2*y-m1) :=Zp (Yn _ _) ht_nn;nlinarith[sq_nonneg (t-max 0 (1-2*y-m1))]
  exact (by linarith:y*(1-y)+t*(1-2*y-m1)-t^2/2 ≤ y*(1-y)+(max 0 (1-2*y-m1))^2/2).trans ((Ym _ _).trans (Yn _ _))
 ·have hh_lt_m1:h≤ m1:=div_le_div_of_nonneg_right (by exact_mod_cast (by omega:h_nat≤ m₁)) hN_pos.le
  have hby:beta=1-y:=by dsimp only[y];ring
  rw[hby];have h1:h*y≤ m1*y:=Zo hh_lt_m1 hy_nn
  exact (by linarith:h*y+(max 0 (1-y-m1))^2/2 ≤ m1*y+(max 0 (1-y-m1))^2/2).trans ((Yn _ _).trans (Yn _ _))
lemma Vy (a b k:ℕ) (hka:k≤ a+1) (hkb:k≤ b+1) :k^2≤2*(((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>p.1+p.2< k)).card:=by
 let E:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>p.1+p.2< k)
 have hsub:(range k).biUnion (fun u=>(range (k-u)).image (fun v=>(u,v)))⊆E:=by
  intro p hp;obtain⟨u,hu,hp2⟩:=mem_biUnion.mp hp;obtain⟨v,hv,rfl⟩:=Zi.mp hp2;rw[mem_range] at hu hv
  exact Za.mpr ⟨Zh.mpr
   ⟨Zb.mpr ⟨Nat.zero_le _,by omega⟩,Zb.mpr ⟨Nat.zero_le _,by omega⟩⟩,by omega⟩
 have hdisj_u:Set.PairwiseDisjoint (range k:Set ℕ)
   (fun u=>(range (k-u)).image (fun v=>(u,v))):=by
  intro u₁ _ u₂ _ hne;simp only[Function.onFun];rw[Zk];intro p h1 h2;obtain⟨v₁,-,rfl⟩:=Zi.mp h1;obtain⟨v₂,-,heq⟩:=Zi.mp h2;exact hne (congrArg Prod.fst heq).symm
 have hcard_u:∑ u∈range k,(k-u)≤ E.card:=by
  calc ∑ u∈range k,(k-u)
      = ∑ u∈range k,((range (k-u)).image (fun v=>(u,v))).card:=by
        refine Finset.sum_congr rfl fun u _=>?_
        rw[card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),card_range]
    _=((range k).biUnion (fun u=>(range (k-u)).image (fun v=>(u,v)))).card :=
        (card_biUnion hdisj_u).symm
    _≤ E.card:=Zm hsub
 have hsum_tri:∀ n:ℕ,2*∑ u∈range n,(n-u)=n*(n+1):=by
  intro n;induction n with
  | zero=>simp
  | succ r ih =>
   rw[sum_range_succ'];simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub];nlinarith
 have h2:2*∑ u∈range k,(k-u)=k*(k+1):=hsum_tri k
 have hsq:k^2≤ k*(k+1):=by rw[sq];exact Yd k (Nat.le_succ k)
 dsimp only[E] at hcard_u;omega
lemma Xo (a b m':ℕ) (ha:a≤ m') (hb:m'≤ b+1) :2*(((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>m'≤ p.1+p.2)).card ≤(a+1)*(2*(b+1-m')+a):=by
 let S:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>m'≤ p.1+p.2)
 have hsub:S⊆(Icc 0 a).biUnion (fun u=>(Icc (m'-u) b).image (fun v=>(u,v))):=by
  intro ⟨u,v⟩ hp;obtain⟨hP,hge⟩:=Za.mp hp;obtain⟨hu,hv⟩:=Zh.mp hP
  exact mem_biUnion.mpr ⟨u,hu,Zi.mpr ⟨v,Zb.mpr ⟨by omega,(Zb.mp hv).2⟩,rfl⟩⟩
 have hScard:S.card≤∑ u∈Icc 0 a,(b+1-(m'-u)):=by
  calc S.card≤_:=(Zm hsub).trans card_biUnion_le
    _≤∑ u∈Icc 0 a,(Icc (m'-u) b).card:=Finset.sum_le_sum fun _ _=>card_image_le
    _=∑ u∈Icc 0 a,(b+1-(m'-u)):=Finset.sum_congr rfl fun _ _=>Nat.card_Icc _ _
 have hterm:∀ u∈Icc 0 a,b+1-(m'-u)=(b+1-m')+u:=by intro u hu;have:=(Zb.mp hu).2;omega
 rw[Finset.sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,Nat.sub_zero,smul_eq_mul] at hScard
 have hsumu:∀ n:ℕ,2*∑ u∈Icc 0 n,u=n*(n+1):=by
  intro n;induction n with
  | zero=>simp
  | succ k ih=>rw[sum_Icc_succ_top (Nat.zero_le _)];nlinarith
 have hsu:=hsumu a
 have hmul:2*((a+1)*(b+1-m')+∑ u∈Icc 0 a,u)=(a+1)*(2*(b+1-m')+a):=by rw[Nat.mul_add,←Nat.mul_assoc,hsu];ring
 dsimp only[S] at hScard;omega
lemma V5 (N c m₁ h_nat:ℕ) (hN:1≤ N) (hc1:1≤ c) (hcN:c≤ N)
  (hm1:1≤ m₁) (hh1:1≤ h_nat) (hh_lt_c:h_nat≤ c-1) :
  let a:=h_nat-1
  let b:=c-1-h_nat
  let m':=m₁-1
  let beta:ℝ:=(c:ℝ)/(N:ℝ)
  let y:ℝ:=1-beta
  let m1:ℝ:=(m₁:ℝ)/(N:ℝ)
  let h:ℝ:=(h_nat:ℝ)/(N:ℝ)
  let PairSet:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>m'≤ p.1+p.2)
  h*y*(N:ℝ)^2+(PairSet.card:ℝ) ≤ max (max (if 2*m1≤ beta then 1/4-m1^2/2 else 0)
        (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
     (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
        (m1*y+(max 0 (1-y-m1))^2/2))*(N:ℝ)^2 +
   8*(N:ℝ):=by
 intro a b m' beta y m1 h PairSet
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hh_le_beta:h≤ beta:=div_le_div_of_nonneg_right (by exact_mod_cast (by omega:h_nat≤ c)) hN_pos.le
 have ha_R:(a:ℝ)≤ h*(N:ℝ):=by dsimp only[a,h];field_simp;exact_mod_cast Nat.sub_le h_nat 1
 have hb_R:(b:ℝ)≤(beta-h)*(N:ℝ):=by
  have:(b:ℝ)≤((c-h_nat:ℕ):ℝ):=by exact_mod_cast (by dsimp only[b];omega:b≤ c-h_nat)
  have h2:(beta-h)*(N:ℝ)=((c-h_nat:ℕ):ℝ):=by
   dsimp only[beta,h];rw[Nat.cast_sub (by omega:h_nat≤ c)];field_simp
  linarith only[this,h2]
 have haN:(a:ℝ)≤(N:ℝ):=by exact_mod_cast (by dsimp only[a];omega:a≤ N)
 have hbN:(b:ℝ)≤(N:ℝ):=by exact_mod_cast (by dsimp only[b];omega:b≤ N)
 have hPair_bd:(PairSet.card:ℝ) ≤(if m₁≤ h_nat/\m₁≤ c-h_nat then h*(beta-h)-m1^2/2
    else if h_nat≤ m₁/\m₁≤ c-h_nat then h*(beta-m1)-h^2/2
    else if m₁≤ h_nat/\c-h_nat≤ m₁ then (beta-h)*(beta-m1)-(beta-h)^2/2
    else (max 0 (beta-m1))^2/2)*(N:ℝ)^2+8*(N:ℝ):=by
  split_ifs with hC1 hC2 hC3
  ·have hpart:PairSet.card+(((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>p.1+p.2< m')).card =(a+1)*(b+1):=by
    have hcomp:((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>p.1+p.2< m') =((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>¬ (m'≤ p.1+p.2)) :=filter_congr fun _ _=>by omega
    dsimp only[PairSet];rw[hcomp,card_filter_add_card_filter_not,card_product,Nat.card_Icc,Nat.card_Icc];simp
   have hbelow:=Vy a b m' (by dsimp only[a,m'];omega) (by dsimp only[b,m'];omega)
   have hP_nat:2*PairSet.card+m'^2≤2*((a+1)*(b+1)):=by omega
   have hP_R:2*(PairSet.card:ℝ)+((m₁:ℝ)-1)^2≤2*(((a:ℝ)+1)*((b:ℝ)+1)):=by
    have h1:(2*PairSet.card+m'^2:ℝ)≤(2*((a+1)*(b+1)):ℝ):=by exact_mod_cast hP_nat
    rw[show (m':ℝ)=(m₁:ℝ)-1 by dsimp only[m'];rw[Nat.cast_sub hm1,Nat.cast_one]] at h1;linarith only[h1]
   have hm1N:(m₁:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:m₁≤ N)
   have hprod:((a:ℝ)+1)*((b:ℝ)+1)≤ h*(beta-h)*(N:ℝ)^2+3*(N:ℝ):=by
    have h1:(a:ℝ)*(b:ℝ)≤ h*(beta-h)*(N:ℝ)^2:=by
     have:h*(beta-h)*(N:ℝ)^2=(h*(N:ℝ))*((beta-h)*(N:ℝ)):=by ring
     rw[this];exact mul_le_mul ha_R hb_R (Nat.cast_nonneg _) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hN_pos.le)
    have h1N:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
    nlinarith only[h1,haN,hbN,h1N]
   have hm1_sq:m1^2*(N:ℝ)^2=(m₁:ℝ)^2:=by dsimp only[m1];rw[div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hN_pos.ne')]
   nlinarith only[hP_R,hprod,hm1_sq,hm1N,hN_pos]
  ·have hsum_le:2*PairSet.card≤(a+1)*(2*(b+1-m')+a) :=Xo a b m' (by dsimp only[a,m'];omega) (by dsimp only[b,m'];omega)
   have hR:2*(PairSet.card:ℝ)≤((a:ℝ)+1)*(2*((b:ℝ)+1-((m₁:ℝ)-1))+(a:ℝ)):=by
    have h1:(2*PairSet.card:ℝ)≤((a+1:ℕ):ℝ)*((2*(b+1-m')+a:ℕ):ℝ):=by exact_mod_cast hsum_le
    have hbm:m'≤ b+1:=by dsimp only[b,m'];omega
    have hm'R:(m':ℝ)=(m₁:ℝ)-1:=by dsimp only[m'];rw[Nat.cast_sub hm1,Nat.cast_one]
    have hcast:((2*(b+1-m')+a:ℕ):ℝ)=2*((b:ℝ)+1-((m₁:ℝ)-1))+(a:ℝ):=by rw[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hbm,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hm'R]
    rw[hcast,Nat.cast_add,Nat.cast_one] at h1;linarith only[h1]
   have halg:(h*(beta-m1)-h^2/2)*(N:ℝ)^2 =(h*(N:ℝ))*(((c:ℝ)-(m₁:ℝ))-(h*(N:ℝ))/2):=by dsimp only[h,beta,m1];field_simp
   have ha_eq:(a:ℝ)+1=h*(N:ℝ):=by dsimp only[a,h];rw[Nat.cast_sub hh1,Nat.cast_one,div_mul_cancel₀ _ hN_pos.ne'];ring
   have hba:(b:ℝ)+(a:ℝ)+2=(c:ℝ):=by
    have:b+a+2=c:=by dsimp only[a,b];omega
    exact_mod_cast this
   have hb_m:(2*((b:ℝ)+1-((m₁:ℝ)-1))+(a:ℝ))=2*((c:ℝ)-(m₁:ℝ))-((a:ℝ)+1)+1:=by linarith only[hba]
   have hhh:h*(N:ℝ)≤(N:ℝ):=by rw[←ha_eq];exact_mod_cast (by dsimp only[a];omega:a+1≤ N)
   nlinarith only[hR,halg,ha_eq,hb_m,hhh,hN_pos]
  ·have hswap:PairSet.card=(((Icc 0 b) ×ˢ (Icc 0 a)).filter (fun p=>m'≤ p.1+p.2)).card:=by
    refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
    ·intro ⟨u,v⟩ hp;simp only[PairSet,Za,Zh] at hp ⊢
     exact⟨⟨hp.1.2,hp.1.1⟩,by omega⟩
    ·intro ⟨u₁,v₁⟩ _ ⟨u₂,v₂⟩ _ heq;simp only[Prod.mk.injEq] at heq;exact Prod.ext heq.2 heq.1
    ·intro ⟨v,u⟩ hp;simp only[Za,Zh] at hp
     exact⟨(u,v),Za.mpr ⟨Zh.mpr ⟨hp.1.2,hp.1.1⟩,by omega⟩,rfl⟩
   have hsum_le:2*PairSet.card≤(b+1)*(2*(a+1-m')+b):=by
    rw[hswap];exact Xo b a m' (by dsimp only[b,m'];omega) (by dsimp only[a,m'];omega)
   have hR:2*(PairSet.card:ℝ)≤((b:ℝ)+1)*(2*((a:ℝ)+1-((m₁:ℝ)-1))+(b:ℝ)):=by
    have h1:(2*PairSet.card:ℝ)≤((b+1:ℕ):ℝ)*((2*(a+1-m')+b:ℕ):ℝ):=by exact_mod_cast hsum_le
    have ham:m'≤ a+1:=by dsimp only[a,m'];omega
    have hm'R:(m':ℝ)=(m₁:ℝ)-1:=by dsimp only[m'];rw[Nat.cast_sub hm1,Nat.cast_one]
    have hcast:((2*(a+1-m')+b:ℕ):ℝ)=2*((a:ℝ)+1-((m₁:ℝ)-1))+(b:ℝ):=by rw[Nat.cast_add,Nat.cast_mul,Nat.cast_sub ham,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hm'R]
    rw[hcast,Nat.cast_add,Nat.cast_one] at h1;linarith only[h1]
   have halg:((beta-h)*(beta-m1)-(beta-h)^2/2)*(N:ℝ)^2 =((beta-h)*(N:ℝ))*(((c:ℝ)-(m₁:ℝ))-((beta-h)*(N:ℝ))/2):=by dsimp only[h,beta,m1];field_simp
   have hb_eq:(b:ℝ)+1=(beta-h)*(N:ℝ):=by
    dsimp only[b,beta,h]
    have:c-1-h_nat+1=c-h_nat:=by omega
    rw[show ((c-1-h_nat:ℕ):ℝ)+1=((c-h_nat:ℕ):ℝ) by exact_mod_cast this,Nat.cast_sub (by omega:h_nat≤ c),sub_mul,div_mul_cancel₀ _ hN_pos.ne',div_mul_cancel₀ _ hN_pos.ne']
   have hba:(b:ℝ)+(a:ℝ)+2=(c:ℝ):=by
    have:b+a+2=c:=by dsimp only[a,b];omega
    exact_mod_cast this
   have ha_m:2*((a:ℝ)+1-((m₁:ℝ)-1))+(b:ℝ)=2*((c:ℝ)-(m₁:ℝ))-((b:ℝ)+1)+1:=by linarith only[hba]
   have hbh_le:(beta-h)*(N:ℝ)≤(N:ℝ):=by rw[←hb_eq];exact_mod_cast (by dsimp only[b];omega:b+1≤ N)
   nlinarith only[hR,halg,hb_eq,ha_m,hbh_le,hN_pos]
  ·have h1:=Xm a b m'
   have hf:fInt ((a+b:ℕ):ℝ) (m':ℝ)≤(max 0 (beta-m1))^2/2*(N:ℝ)^2:=by
    have hba:a+b+1≤ c:=by dsimp only[a,b];omega
    have h2m:((a+b:ℕ):ℝ)≤2*(m':ℝ):=by exact_mod_cast (by dsimp only[a,b,m'];omega:a+b≤2*m')
    have hle_diff:((a+b:ℕ):ℝ)-(m':ℝ)≤ max 0 (beta-m1)*(N:ℝ):=by
     have hle1:((a+b:ℕ):ℝ)-(m':ℝ)≤(beta-m1)*(N:ℝ):=by
      have hc':(beta-m1)*(N:ℝ)=(c:ℝ)-(m₁:ℝ):=by dsimp only[beta,m1];rw[sub_mul,div_mul_cancel₀ _ hN_pos.ne',div_mul_cancel₀ _ hN_pos.ne']
      rw[hc',show (m':ℝ)=(m₁:ℝ)-1 by dsimp only[m'];rw[Nat.cast_sub hm1,Nat.cast_one]]
      have hR':((a+b:ℕ):ℝ)+1≤(c:ℝ):=by exact_mod_cast hba
      linarith only[hR']
     exact hle1.trans (Zo (Yn _ _) hN_pos.le)
    unfold fInt
    split_ifs with hlt h2ge
    ·positivity
    ·have heq:((a+b:ℕ):ℝ)=2*(m':ℝ):=le_antisymm h2m h2ge
     have h4:((a+b:ℕ):ℝ)^2/4-(m':ℝ)^2/2=(((a+b:ℕ):ℝ)-(m':ℝ))^2/2:=by rw[heq];ring
     rw[h4]
     have hnn:0≤((a+b:ℕ):ℝ)-(m':ℝ):=by linarith only[hlt]
     have hsq:=pow_le_pow_left₀ hnn hle_diff 2;rw[mul_pow] at hsq;linarith only[hsq]
    ·have hnn:0≤((a+b:ℕ):ℝ)-(m':ℝ):=by linarith only[hlt]
     have hsq:=pow_le_pow_left₀ hnn hle_diff 2;rw[mul_pow] at hsq;linarith only[hsq]
   have habN:((a+b:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast (by dsimp only[a,b];omega:a+b≤ N)
   have h1N:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith only[h1,hf,habN,h1N]
 have hcomb:=Kc N c m₁ h_nat hN hcN (by omega)
 dsimp only at hcomb;have hmul:=Zo hcomb (sq_nonneg (N:ℝ));rw[add_mul] at hmul;linarith only[hPair_bd,hmul]

end Szabo272
