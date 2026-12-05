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
public import Szabo272LicensedPart04

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Va (a L q r:ℕ) (hq:1≤ q) :((Icc (a+1) (a+L)).filter (fun x=>x % q=r)).card≤ L/q+1:=by
 rcases Nat.eq_zero_or_pos L with rfl|hLpos
 ·simp
 ·set S:=(Icc (a+1) (a+L)).filter (fun x=>x % q=r)
  rcases S.eq_empty_or_nonempty with hSe|hSne
  ·rw[hSe];simp
  ·let m:=S.min' hSne
   have hmS:m∈S:=min'_mem S hSne;have hmI:m∈Icc (a+1) (a+L):=(Za.mp hmS).1;have hmr:m % q=r:=(Za.mp hmS).2
   have hinj:Set.InjOn (fun x=>(x-m)/q) (S:Set ℕ):=by
    intro x hx y hy hxy;have hxS:=Zc.mp hx;have hyS:=Zc.mp hy;have hxm:m≤ x:=min'_le S x hxS;have hym:m≤ y:=min'_le S y hyS;have hxr:x % q=m % q:=((Za.mp hxS).2).trans hmr.symm;have hyr:y % q=m % q:=((Za.mp hyS).2).trans hmr.symm;obtain⟨kx,hkx⟩:=(Nat.modEq_iff_dvd' hxm).mp hxr.symm;obtain⟨ky,hky⟩:=(Nat.modEq_iff_dvd' hym).mp hyr.symm
    have hdx:(x-m)/q=kx:=by rw[hkx,Nat.mul_div_cancel_left _ (by omega)]
    have hdy:(y-m)/q=ky:=by rw[hky,Nat.mul_div_cancel_left _ (by omega)]
    have hkeq:kx=ky:=by rw[←hdx,←hdy];exact hxy
    rw[hkeq] at hkx;omega
   have hmaps:Set.MapsTo (fun x=>(x-m)/q) (S:Set ℕ) (range (L/q+1):Set ℕ):=by
    intro x hx;have hxS:=Zc.mp hx;have hxI:=Zb.mp (Za.mp hxS).1;have hmI':=Zb.mp hmI
    refine Zc.mpr (mem_range.mpr ?_)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega:x-m≤ L))
   exact (card_le_card_of_injOn _ hmaps hinj).trans (by rw[card_range])
lemma Wt (N a L b M:ℕ) (hN:1≤ N)
  (haL:a+L≤ N) (hbM:b+M≤ N) :
  ((((Icc (a+1) (a+L)) ×ˢ (Icc (b+1) (b+M))).filter
   (fun p=>1< Nat.gcd p.1 p.2)).card:ℝ) ≤
   (43/100:ℝ)*(L:ℝ)*(M:ℝ)+50*(N:ℝ)*(log (N:ℝ)+2):=by
 let I:=Icc (a+1) (a+L)
 let J:=Icc (b+1) (b+M)
 let Bad:=(I ×ˢ J).filter (fun p=>1< Nat.gcd p.1 p.2)
 let B2:=(I ×ˢ J).filter (fun p=>2 ∣ p.1/\2 ∣ p.2)
 let B3:=(I ×ˢ J).filter (fun p=>3 ∣ p.1/\3 ∣ p.2/\¬ (2 ∣ p.1/\2 ∣ p.2))
 let B5:=(I ×ˢ J).filter (fun p=>5 ∣ p.1/\5 ∣ p.2/\¬ (2 ∣ p.1/\2 ∣ p.2)/\¬ (3 ∣ p.1/\3 ∣ p.2))
 let B7:=(I ×ˢ J).filter (fun p=>7 ∣ p.1/\7 ∣ p.2)
 let Thi:=(Icc 5 N).filter (fun t=>t≠7/\t≠10)
 let Bhi:=Thi.biUnion (fun t =>
  (I ×ˢ J).filter (fun p=>(2*t+1) ∣ p.1/\(2*t+1) ∣ p.2))
 have hcover:Bad⊆B2∪B3∪B5∪B7∪Bhi:=by
  intro p hp;obtain⟨hpIJ,hgcd⟩:=Za.mp hp
  have hminP:(Nat.gcd p.1 p.2).minFac.Prime:=Nat.minFac_prime (by omega)
  set q:=(Nat.gcd p.1 p.2).minFac;have hq1:q ∣ p.1:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _);have hq2:q ∣ p.2:=(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  by_cases h2:2 ∣ p.1/\2 ∣ p.2
  ·exact Ze _ (Ze _ (Ze _
    (Ze _ (Za.mpr ⟨hpIJ,h2⟩))))
  by_cases h3:3 ∣ p.1/\3 ∣ p.2
  ·exact Ze _ (Ze _ (Ze _
    (Zg _ (Za.mpr ⟨hpIJ,h3.1,h3.2,h2⟩))))
  by_cases h5:5 ∣ p.1/\5 ∣ p.2
  ·exact Ze _ (Ze _ (Zg _
    (Za.mpr ⟨hpIJ,h5.1,h5.2,h2,h3⟩)))
  by_cases h7:7 ∣ p.1/\7 ∣ p.2
  ·exact Ze _ (Zg _
    (Za.mpr ⟨hpIJ,h7⟩))
  refine Zg _ ?_
  have hq11:11≤ q:=by
   have hqne2:q≠2:=fun h=>h2 ⟨h ▸ hq1,h ▸ hq2⟩
   have hqne3:q≠3:=fun h=>h3 ⟨h ▸ hq1,h ▸ hq2⟩
   have hqne5:q≠5:=fun h=>h5 ⟨h ▸ hq1,h ▸ hq2⟩
   have hqne7:q≠7:=fun h=>h7 ⟨h ▸ hq1,h ▸ hq2⟩
   by_contra hlt
   interval_cases q <;> first|omega|exact absurd hminP (by decide)
  have hqodd:Odd q:=hminP.odd_of_ne_two (by omega)
  obtain⟨t,hqt⟩:=hqodd
  have ht7:t≠7:=by intro h;rw[h] at hqt;exact absurd (hqt ▸ hminP) (by decide)
  have ht10:t≠10:=by intro h;rw[h] at hqt;exact absurd (hqt ▸ hminP) (by decide)
  have hp1N:p.1≤ N:=le_trans (Zb.mp (Zh.mp hpIJ).1).2 haL
  have hp1pos:0< p.1:=by have:=(Zb.mp (Zh.mp hpIJ).1).1;omega
  have hqN:q≤ N:=(Nat.le_of_dvd hp1pos hq1).trans hp1N
  refine mem_biUnion.mpr ⟨t,Za.mpr ⟨Zb.mpr ⟨by omega,by omega⟩,ht7,ht10⟩,?_⟩
  rw[←hqt];exact Za.mpr ⟨hpIJ,hq1,hq2⟩
 have hbox_mod:∀ q r1 r2:ℕ,1≤ q →
   (((I ×ˢ J).filter (fun p=>p.1 % q=r1/\p.2 % q=r2)).card:ℝ) ≤((L:ℝ)/(q:ℝ)+1)*((M:ℝ)/(q:ℝ)+1):=by
  intro q r1 r2 hq
  have heq:(I ×ˢ J).filter (fun p=>p.1 % q=r1/\p.2 % q=r2) =(I.filter (fun x=>x % q=r1)) ×ˢ (J.filter (fun y=>y % q=r2)):=by ext p;simp[and_assoc,and_left_comm]
  rw[heq,card_product,Nat.cast_mul]
  have h1:((I.filter (fun x=>x % q=r1)).card:ℝ)≤(L:ℝ)/(q:ℝ)+1:=by
   have hc:(I.filter (fun x=>x % q=r1)).card≤ L/q+1:=Va a L q r1 hq
   calc ((I.filter (fun x=>x % q=r1)).card:ℝ)≤((L/q+1:ℕ):ℝ):=by exact_mod_cast hc
     _=((L/q:ℕ):ℝ)+1:=by push_cast;rfl
     _≤(L:ℝ)/(q:ℝ)+1:=by linarith[Nat.cast_div_le (m:=L) (n:=q) (α:=ℝ)]
  have h2:((J.filter (fun y=>y % q=r2)).card:ℝ)≤(M:ℝ)/(q:ℝ)+1:=by
   have hc:(J.filter (fun y=>y % q=r2)).card≤ M/q+1:=Va b M q r2 hq
   calc ((J.filter (fun y=>y % q=r2)).card:ℝ)≤((M/q+1:ℕ):ℝ):=by exact_mod_cast hc
     _=((M/q:ℕ):ℝ)+1:=by push_cast;rfl
     _≤(M:ℝ)/(q:ℝ)+1:=by linarith[Nat.cast_div_le (m:=M) (n:=q) (α:=ℝ)]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
 have hLN:(L:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:L≤ N)
 have hMN:(M:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:M≤ N)
 have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
 have hB2:(B2.card:ℝ)≤(1/4:ℝ)*(L:ℝ)*(M:ℝ)+2*(N:ℝ):=by
  have heq:B2=(I ×ˢ J).filter (fun p=>p.1 % 2=0/\p.2 % 2=0):=by ext p;simp[B2,Nat.dvd_iff_mod_eq_zero]
  rw[heq]
  have h:=hbox_mod 2 0 0 (by omega)
  push_cast at h;nlinarith
 have hB3:(B3.card:ℝ)≤(1/12:ℝ)*(L:ℝ)*(M:ℝ)+4*(N:ℝ):=by
  let R3:Zf (ℕ × ℕ):={(0,3),(3,0),(3,3)}
  have hsub3:B3⊆R3.biUnion (fun r=>(I ×ˢ J).filter (fun p=>p.1 % 6=r.1/\p.2 % 6=r.2)):=by
   intro p hp;obtain⟨hpIJ,h31,h32,hnot2⟩:=Za.mp hp
   refine mem_biUnion.mpr ⟨(p.1 % 6,p.2 % 6),?_,Za.mpr ⟨hpIJ,rfl,rfl⟩⟩
   simp only[R3,Zx,Zj,Prod.mk.injEq];omega
  have hcard3:(B3.card:ℝ)≤∑ r∈R3,(((I ×ˢ J).filter (fun p=>p.1 % 6=r.1/\p.2 % 6=r.2)).card:ℝ):=by
   have:=(Zm hsub3).trans card_biUnion_le
   exact_mod_cast this
  calc (B3.card:ℝ)
      ≤ ∑ _r∈R3,(((L:ℝ)/6+1)*((M:ℝ)/6+1)) :=hcard3.trans (Finset.sum_le_sum fun r _=>by simpa using hbox_mod 6 r.1 r.2 (by omega))
    _=3*(((L:ℝ)/6+1)*((M:ℝ)/6+1)):=by
        rw[Finset.sum_const];have:R3.card=3:=by decide
        rw[this,nsmul_eq_mul];norm_num
    _≤(1/12:ℝ)*(L:ℝ)*(M:ℝ)+4*(N:ℝ):=by nlinarith
 have hB5:(B5.card:ℝ)≤(2/75:ℝ)*(L:ℝ)*(M:ℝ)+26*(N:ℝ):=by
  let R5:Zf (ℕ × ℕ) :=((range 30) ×ˢ (range 30)).filter (fun r =>
    5 ∣ r.1/\5 ∣ r.2/\¬ (2 ∣ r.1/\2 ∣ r.2)/\¬ (3 ∣ r.1/\3 ∣ r.2))
  have hR5card:R5.card=24:=by decide
  have hsub5:B5⊆R5.biUnion (fun r=>(I ×ˢ J).filter (fun p=>p.1 % 30=r.1/\p.2 % 30=r.2)):=by
   intro p hp;obtain⟨hpIJ,h51,h52,hnot2,hnot3⟩:=Za.mp hp
   refine mem_biUnion.mpr ⟨(p.1 % 30,p.2 % 30),?_,Za.mpr ⟨hpIJ,rfl,rfl⟩⟩
   simp only[R5,Za,Zh,mem_range]
   refine⟨⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega)⟩,?_,?_,?_,?_⟩
   ·omega
   ·omega
   ·intro ⟨h21,h22⟩;exact hnot2 ⟨by omega,by omega⟩
   ·intro ⟨h31,h32⟩;exact hnot3 ⟨by omega,by omega⟩
  have hcard5:(B5.card:ℝ)≤∑ r∈R5,(((I ×ˢ J).filter (fun p=>p.1 % 30=r.1/\p.2 % 30=r.2)).card:ℝ):=by
   have:=(Zm hsub5).trans card_biUnion_le
   exact_mod_cast this
  calc (B5.card:ℝ)
      ≤ ∑ _r∈R5,(((L:ℝ)/30+1)*((M:ℝ)/30+1)) :=hcard5.trans (Finset.sum_le_sum fun r _=>by simpa using hbox_mod 30 r.1 r.2 (by omega))
    _=24*(((L:ℝ)/30+1)*((M:ℝ)/30+1)):=by
        rw[Finset.sum_const,hR5card,nsmul_eq_mul];norm_num
    _≤(2/75:ℝ)*(L:ℝ)*(M:ℝ)+26*(N:ℝ):=by nlinarith
 have hB7:(B7.card:ℝ)≤(1/49:ℝ)*(L:ℝ)*(M:ℝ)+2*(N:ℝ):=by
  have heq:B7=(I ×ˢ J).filter (fun p=>p.1 % 7=0/\p.2 % 7=0):=by ext p;simp[B7,Nat.dvd_iff_mod_eq_zero]
  rw[heq]
  have h:=hbox_mod 7 0 0 (by omega)
  push_cast at h;nlinarith
 have hBhi:(Bhi.card:ℝ)≤(45/1000:ℝ)*(L:ℝ)*(M:ℝ)+2*(N:ℝ)*(log (N:ℝ)+2):=by
  have h1:(Bhi.card:ℝ)≤∑ t∈Thi,(((I ×ˢ J).filter (fun p=>(2*t+1) ∣ p.1/\(2*t+1) ∣ p.2)).card:ℝ):=by exact_mod_cast card_biUnion_le
  have h2:∀ t∈Thi,(((I ×ˢ J).filter (fun p=>(2*t+1) ∣ p.1/\(2*t+1) ∣ p.2)).card:ℝ) ≤(L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2+((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)+1:=by
   intro t ht
   have heq:(I ×ˢ J).filter (fun p=>(2*t+1) ∣ p.1/\(2*t+1) ∣ p.2) =(I ×ˢ J).filter (fun p=>p.1 % (2*t+1)=0/\p.2 % (2*t+1)=0):=by ext p;simp[Nat.dvd_iff_mod_eq_zero]
   rw[heq]
   have h:=hbox_mod (2*t+1) 0 0 (by omega)
   push_cast at h
   have hring:((L:ℝ)/(2*(t:ℝ)+1)+1)*((M:ℝ)/(2*(t:ℝ)+1)+1) =(L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2+((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)+1:=by
    have hpos:(2*(t:ℝ)+1)≠0:=by positivity
    field_simp;ring
   linarith
  have hsum1:∑ t∈Thi,(L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2 ≤(45/1000:ℝ)*(L:ℝ)*(M:ℝ):=by
   have heq:∑ t∈Thi,(L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2 =(L:ℝ)*(M:ℝ)*∑ t∈Thi,(1:ℝ)/(2*(t:ℝ)+1)^2:=by
    rw[Finset.mul_sum];refine Finset.sum_congr rfl fun t _=>?_;ring
   rw[heq]
   have hsubT:Thi⊆({5,6,8,9}:Zf ℕ)∪Icc 11 N:=by
    intro t ht;obtain⟨htI,h7,h10⟩:=Za.mp ht
    have:=Zb.mp htI
    simp only[Zd,Zx,Zj,Zb];omega
   have hdisjT:Disjoint ({5,6,8,9}:Zf ℕ) (Icc 11 N):=by
    rw[Zk];intro t h1 h2;simp only[Zx,Zj] at h1
    have:=(Zb.mp h2).1;omega
   have htail:=Xq 11 N (by omega)
   have hsumT:∑ t∈Thi,(1:ℝ)/(2*(t:ℝ)+1)^2≤45/1000:=by
    calc ∑ t∈Thi,(1:ℝ)/(2*(t:ℝ)+1)^2
        ≤ ∑ t∈({5,6,8,9}:Zf ℕ)∪Icc 11 N,(1:ℝ)/(2*(t:ℝ)+1)^2 :=sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _=>by positivity)
      _=(∑ t∈({5,6,8,9}:Zf ℕ),(1:ℝ)/(2*(t:ℝ)+1)^2) +
            ∑ t∈Icc 11 N,(1:ℝ)/(2*(t:ℝ)+1)^2:=Finset.sum_union hdisjT
      _≤45/1000:=by
          have h4:∑ t∈({5,6,8,9}:Zf ℕ),(1:ℝ)/(2*(t:ℝ)+1)^2 =1/121+1/169+1/289+1/361:=by norm_num
          rw[h4];norm_num at htail ⊢;linarith
   nlinarith[mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg (α:=ℝ) M)]
  have hsum2:∑ t∈Thi,((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1) ≤2*(N:ℝ)*(log (N:ℝ)+1):=by
   have hstep:∀ t∈Thi,((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)≤(2*(N:ℝ))*((1:ℝ)/(t:ℝ)):=by
    intro t ht
    have htpos:(0:ℝ)<(t:ℝ):=by
     exact_mod_cast (by have:=(Zb.mp (Za.mp ht).1).1;omega:0< t)
    have hnum:(L:ℝ)+(M:ℝ)≤2*(N:ℝ):=by linarith
    calc ((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)
        ≤ (2*(N:ℝ))/(2*(t:ℝ)+1):=div_le_div_of_nonneg_right hnum (by positivity)
      _≤(2*(N:ℝ))/(t:ℝ):=div_le_div_of_nonneg_left (by positivity) htpos (by linarith)
      _=(2*(N:ℝ))*((1:ℝ)/(t:ℝ)):=by ring
   calc ∑ t∈Thi,((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)
       ≤ ∑ t∈Thi,(2*(N:ℝ))*((1:ℝ)/(t:ℝ)):=Finset.sum_le_sum hstep
     _=2*(N:ℝ)*∑ t∈Thi,(1:ℝ)/(t:ℝ):=(Finset.mul_sum _ _ _).symm
     _≤2*(N:ℝ)*∑ t∈Icc 1 N,(1:ℝ)/(t:ℝ):=by
         refine Zp ?_ (by positivity)
         exact sum_le_sum_of_subset_of_nonneg
           (fun t ht=>by
             have h:=Zb.mp (Za.mp ht).1
             exact Zb.mpr ⟨by omega,h.2⟩)
           (fun _ _ _=>by positivity)
     _≤2*(N:ℝ)*(log (N:ℝ)+1) :=
         Zp (Q0 N hN) (by positivity)
  have hsum3:∑ _t∈Thi,(1:ℝ)≤(N:ℝ):=by
   rw[Finset.sum_const,nsmul_eq_mul,mul_one];have hcard:Thi.card≤(Icc 5 N).card:=Zm (Zl _ _);rw[Nat.card_Icc] at hcard
   exact_mod_cast (by omega:Thi.card≤ N)
  calc (Bhi.card:ℝ)
      ≤ ∑ t∈Thi,((L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2+((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)+1) :=h1.trans (Finset.sum_le_sum h2)
    _=(∑ t∈Thi,(L:ℝ)*(M:ℝ)/(2*(t:ℝ)+1)^2) +
        (∑ t∈Thi,((L:ℝ)+(M:ℝ))/(2*(t:ℝ)+1)) +
        ∑ _t∈Thi,(1:ℝ):=by
        rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
    _≤(45/1000:ℝ)*(L:ℝ)*(M:ℝ)+2*(N:ℝ)*(log (N:ℝ)+1)+(N:ℝ):=by
        linarith
    _≤(45/1000:ℝ)*(L:ℝ)*(M:ℝ)+2*(N:ℝ)*(log (N:ℝ)+2):=by
        linarith
 have htot:(Bad.card:ℝ)≤(B2.card:ℝ)+(B3.card:ℝ)+(B5.card:ℝ)+(B7.card:ℝ)+(Bhi.card:ℝ):=by
  have h1:=Zm hcover;have h2:=Yh (B2∪B3∪B5∪B7) Bhi;have h3:=Yh (B2∪B3∪B5) B7;have h4:=Yh (B2∪B3) B5;have h5:=Yh B2 B3
  have hall:Bad.card≤ B2.card+B3.card+B5.card+B7.card+Bhi.card:=by omega
  exact_mod_cast hall
 have hlog_nonneg:0≤ log (N:ℝ):=Real.log_nonneg hN1
 have hLM_nonneg:0≤(L:ℝ)*(M:ℝ):=by positivity
 nlinarith

end Szabo272
