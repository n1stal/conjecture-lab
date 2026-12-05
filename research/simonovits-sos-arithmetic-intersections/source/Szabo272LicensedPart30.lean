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
public import Szabo272LicensedPart29

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Q9 {N:ℕ} {S:Zf ℕ} (hS:S⊆Icc 1 N) :(Qm N S).card=S.card:=by
 unfold Qm
 refine card_image_of_injOn fun x hx y hy hxy=>?_
 have hx':=Zb.mp (hS (Zc.mp hx));have hy':=Zb.mp (hS (Zc.mp hy));omega
lemma Q5 {N:ℕ} {S:Zf ℕ} (hS:S⊆Icc 1 N)
  {x:ℕ} (hx:x∈Icc 1 N) :
  N+1-x∈Qm N S↔x∈S:=by
 have hx':=Zb.mp hx
 constructor
 ·intro h
  obtain⟨z,hz,heq⟩:=Zi.mp h;have hz':=Zb.mp (hS hz)
  have:z=x:=by omega
  rwa[←this]
 ·intro h;exact Zi.mpr ⟨x,h,rfl⟩
lemma V4 {N:ℕ} {S T:Zf ℕ}
  (hS:S⊆Icc 1 N) (hT:T⊆Icc 1 N) :
  Qm N (S∩T)=Qm N S∩Qm N T:=by
 ext y;simp only[Qm,Zi,Zn]
 constructor
 ·rintro⟨x,⟨hxS,hxT⟩,rfl⟩;exact⟨⟨x,hxS,rfl⟩,⟨x,hxT,rfl⟩⟩
 ·rintro⟨⟨x,hxS,rfl⟩,⟨z,hzT,hxz⟩⟩
  have hx':=Zb.mp (hS hxS);have hz':=Zb.mp (hT hzT)
  have:z=x:=by omega
  exact⟨x,⟨hxS,this ▸ hzT⟩,rfl⟩
lemma Xl {N a d k:ℕ} {S:Zf ℕ}
  (hS:S⊆Icc 1 N) (hk:1≤ k)
  (hX:∀ x,x∈S↔∃ i< k,x=a+i*d) :
  ∀ y,y∈Qm N S↔∃ j< k,y=(N+1-(a+(k-1)*d))+j*d:=by
 have hmax:a+(k-1)*d≤ N :=(Zb.mp (hS ((hX _).mpr ⟨k-1,by omega,rfl⟩))).2
 intro y;simp only[Qm,Zi]
 constructor
 ·rintro⟨x,hx,rfl⟩
  obtain⟨i,hi,rfl⟩:=(hX x).mp hx
  refine⟨k-1-i,by omega,?_⟩
  have hmul:i*d+(k-1-i)*d=(k-1)*d:=by rw[←Nat.add_mul];congr 1;omega
  omega
 ·rintro⟨j,hj,rfl⟩
  refine⟨a+(k-1-j)*d,(hX _).mpr ⟨k-1-j,by omega,rfl⟩,?_⟩
  have hmul:(k-1-j)*d+j*d=(k-1)*d:=by rw[←Nat.add_mul];congr 1;omega
  omega
lemma Q8 {N:ℕ} {S:Zf ℕ} (hS:S⊆Icc 1 N) :IsAP (Qm N S)↔IsAP S:=by
 have hfwd:∀ T:Zf ℕ,T⊆Icc 1 N->IsAP T->IsAP (Qm N T):=by intro T hT ⟨a,d,k,hk,hdk,hX⟩;exact⟨N+1-(a+(k-1)*d),d,k,hk,hdk,Xl hT hk hX⟩
 exact⟨fun h=>by rw[←Wn hS];exact hfwd _ (Xz hS) h,hfwd S hS⟩
lemma Xe {N:ℕ} {S:Zf ℕ}
  (hS:S⊆Icc 1 N) (hAP:IsAP S) (h2:2≤ S.card) :
  apStep (Qm N S)=apStep S:=by
 obtain⟨hd1,-,a,k,hk2,-,hX⟩:=Qg hS hAP h2
 exact Kf hk2 hd1 (Xl hS (by omega) hX)
lemma Xg {N c:ℕ} {S:Zf ℕ}
  (hc:c∈Icc 1 N) (hR:S⊆Icc (c+1) N) :
  Qm N S⊆Icc 1 ((N+1-c)-1):=by
 have hc':=Zb.mp hc;intro y hy;obtain⟨x,hx,rfl⟩:=Zi.mp hy;have hx':=Zb.mp (hR hx)
 exact Zb.mpr ⟨by omega,by omega⟩
lemma W1 {N:ℕ} {F:Zf (Zf ℕ)}
  (hF:Zt N F):Zt N (Ql N F):=by
 have hsub:∀ S∈F,S⊆Icc 1 N:=fun S hS=>Zy.mp (hF.1 hS)
 refine⟨?_,?_⟩
 ·intro T hT
  obtain⟨S,hS,rfl⟩:=Zi.mp hT;exact Zy.mpr (Xz (hsub S hS))
 ·intro A hA B hB hAB
  obtain⟨S,hS,rfl⟩:=Zi.mp (Zc.mp hA);obtain⟨T,hT,rfl⟩:=Zi.mp (Zc.mp hB)
  have hST:S≠T:=fun h=>hAB (by rw[h])
  obtain⟨l,hl,hl'⟩:=hF.2 (Zc.mpr hS) (Zc.mpr hT) hST;have hAP_ST:IsAP (S∩T):=Qn (S∩T) l hl hl';rw[←V4 (hsub S hS) (hsub T hT)];exact Vn ((Q8 (Yf.trans (hsub S hS))).mpr hAP_ST)
lemma Wi {N:ℕ} {F:Zf (Zf ℕ)}
  (hsub:∀ S∈F,S⊆Icc 1 N):(Ql N F).card=F.card:=by
 unfold Ql
 refine card_image_of_injOn fun S hS T hT hST=>?_
 have h1:=Wn (hsub S (Zc.mp hS));have h2:=Wn (hsub T (Zc.mp hT));rw[←h1,←h2,hST]
lemma Q3 {N:ℕ} {F G:Zf (Zf ℕ)}
  (hF:∀ S∈F,S⊆Icc 1 N) (hG:∀ S∈G,S⊆Icc 1 N)
  (hdisj:Disjoint F G):Disjoint (Ql N F) (Ql N G):=by
 rw[Zk];intro A hAF hAG;obtain⟨S,hS,rfl⟩:=Zi.mp hAF;obtain⟨T,hT,hST⟩:=Zi.mp hAG
 have heq:S=T:=by have h1:=Wn (hF S hS);have h2:=Wn (hG T hT);rw[←h1,←h2,hST]
 exact Zk.mp hdisj hS (heq ▸ hT)
lemma Xi {N:ℕ} {A:Zf ℕ}
  (hsub:A⊆Icc 1 N) (hAP:IsAP A) (h2:2≤ A.card) :
  ∀ x∈A,∀ y∈A,x % apStep A=y % apStep A:=by
 obtain⟨-,-,a,k,-,-,hX⟩:=Qg hsub hAP h2;intro x hx y hy;obtain⟨i,-,rfl⟩:=(hX x).mp hx;obtain⟨j,-,rfl⟩:=(hX y).mp hy;rw[Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
lemma Wj {N c:ℕ} {A:Zf ℕ}
  (hsub:A⊆Icc 1 N) (hAP:IsAP A) (h2:2≤ A.card) (hcA:c∉A)
  (hmod:∀ x∈A,x % apStep A=c % apStep A) :
  A⊆Icc 1 (c-1)\/A⊆Icc (c+1) N:=by
 obtain⟨hd1,-,a,k,hk2,-,hX⟩:=Qg hsub hAP h2;set d:=apStep A
 by_cases hca:c< a
 ·right
  intro x hx;obtain⟨i,-,rfl⟩:=(hX x).mp hx;have hxN:=(Zb.mp (hsub hx)).2
  exact Zb.mpr ⟨by omega,hxN⟩
 ·by_cases htop:a+(k-1)*d< c
  ·left
   intro x hx;obtain⟨i,hi,rfl⟩:=(hX x).mp hx;have hx1:=(Zb.mp (hsub hx)).1
   have hmul:i*d≤(k-1)*d:=Yc d (by omega)
   exact Zb.mpr ⟨hx1,by omega⟩
  ·exfalso
   have haA:a∈A:=(hX a).mpr ⟨0,by omega,by simp⟩
   have hamod:a % d=c % d:=hmod a haA;have hda:=Nat.div_add_mod a d;have hdc:=Nat.div_add_mod c d
   have hdiv_le:a/d≤ c/d:=Nat.div_le_div_right (by omega)
   set i:=c/d-a/d
   have hci:c=a+i*d:=by
    have h1:d*(a/d)+i*d=d*(c/d):=by rw[Nat.mul_comm d (a/d),Nat.mul_comm d (c/d),←Nat.add_mul];congr 1;omega
    omega
   have hi_lt:i< k:=by
    have:i*d≤(k-1)*d:=by omega
    have:i≤ k-1:=Nat.le_of_mul_le_mul_right this (by omega)
    omega
   exact hcA ((hX c).mpr ⟨i,hi_lt,hci⟩)
lemma Wu {N c:ℕ} {F:Zf (Zf ℕ)}
  (hF:Zt N F)
  (hne:∀ A∈F,A.Nonempty)
  (hone:∀ A∈F,A⊆Icc 1 (c-1)\/A⊆Icc (c+1) N) :
  (∀ A∈F,A⊆Icc 1 (c-1))\/(∀ A∈F,A⊆Icc (c+1) N):=by
 by_cases hL:∀ A∈F,A⊆Icc 1 (c-1)
 ·exact Or.inl hL
 ·right
  push Not at hL
  obtain⟨A₀,hA₀,hnotL⟩:=hL;have hA₀R:A₀⊆Icc (c+1) N:=(hone A₀ hA₀).resolve_left hnotL;intro B hB
  rcases hone B hB with hBL|hBR
  ·exfalso
   have hneB:B≠A₀:=by
    rintro rfl
    obtain⟨x,hx⟩:=hne B hB;have h1:=(Zb.mp (hBL hx)).2;have h2:=(Zb.mp (hA₀R hx)).1;omega
   obtain⟨x,hx⟩:=Qe hF hB hA₀ hneB;have h1:=(Zb.mp (hBL (Zn.mp hx).1)).2;have h2:=(Zb.mp (hA₀R (Zn.mp hx).2)).1;omega
  ·exact hBR
lemma Xp {N m_nat d_max:ℕ} {A:Zf ℕ}
  (hsub:A⊆Icc 1 N) (hAP:IsAP A) (h2:2≤ A.card)
  (hm:m_nat≤ A.card) (hbig:N≤(d_max+1)*(m_nat-1)) :
  apStep A≤ d_max:=by
 obtain⟨-,-,a,k,hk2,hcard,hX⟩:=Qg hsub hAP h2
 have ha1:=(Zb.mp (hsub ((hX a).mpr ⟨0,by omega,by simp⟩))).1
 have hmaxN:=(Zb.mp (hsub ((hX _).mpr ⟨k-1,by omega,rfl⟩))).2
 have hlen:(m_nat-1)*apStep A< N:=by
  have:(m_nat-1)*apStep A≤(k-1)*apStep A:=Yc _ (by omega)
  omega
 by_contra hgt
 have hge:d_max+1≤ apStep A:=by omega
 have:(d_max+1)*(m_nat-1)≤(m_nat-1)*apStep A:=by rw[Nat.mul_comm (m_nat-1)];exact Yc _ hge
 omega
lemma Xx {N c:ℕ} {A B:Zf ℕ}
  (hsub:A⊆Icc 1 N) (hAP:IsAP A) (h2:2≤ A.card) (hcA:c∈A)
  (hmeet:(A∩B).Nonempty) (hB:∀ x∈B,x % 2≠c % 2) :
  Odd (apStep A):=by
 rw[Nat.odd_iff];by_contra hne
 have hdiv:2 ∣ apStep A:=by omega
 obtain⟨z,hz⟩:=hmeet;have hmodA:=Xi hsub hAP h2 z (Zn.mp hz).1 c hcA
 have hmod2:z % 2=c % 2:=by have h1:=Nat.mod_mod_of_dvd z hdiv;have h2':=Nat.mod_mod_of_dvd c hdiv;rw[←h1,←h2',hmodA]
 exact hB z (Zn.mp hz).2 hmod2
lemma Wg (N d₁ d₂ m_nat:ℕ) (hN:1≤ N) (hd₁:1≤ d₁)
  (F:Zf (Zf ℕ)) (hF:Zt N F)
  (hAP:∀ A∈F,IsAP A/\2≤ A.card/\m_nat≤ A.card/\apStep A∈Icc d₁ d₂) :
  (F.card:ℝ) ≤(∑ d∈Icc d₁ d₂,fInt (1/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ)))*(N:ℝ)^2 +8*((d₂+1-d₁:ℕ):ℝ)*(N:ℝ):=by
 have hsub:∀ A∈F,A⊆Icc 1 N:=fun A hA=>Zy.mp (hF.1 hA)
 have hpart:F.card=∑ d∈Icc d₁ d₂,(F.filter (fun A=>apStep A=d)).card:=by
  rw[←card_biUnion]
  ·congr 1;ext A
   simp only[mem_biUnion,Za]
   exact⟨fun hA=>⟨apStep A,(hAP A hA).2.2.2,hA,rfl⟩,fun ⟨_,_,hA,_⟩=>hA⟩
  ·intro a _ b _ hab
   simp only[Function.onFun];rw[Zk];intro A h1 h2;exact hab ((Za.mp h1).2.symm.trans (Za.mp h2).2)
 have hper:∀ d∈Icc d₁ d₂,((F.filter (fun A=>apStep A=d)).card:ℝ) ≤ fInt (1/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ))*(N:ℝ)^2+8*(N:ℝ):=by
  intro d hd;have hd1:1≤ d:=le_trans hd₁ (Zb.mp hd).1
  refine Qy N 1 N d m_nat hN hd1 le_rfl
   (fun _=>by rw[one_mul];exact_mod_cast Nat.sub_le N 1)
   (F.filter (fun A=>apStep A=d))
   (fun A hA=>hsub A (Za.mp hA).1)
   (fun A hA=>by
    obtain⟨hAF,hst⟩:=Za.mp hA;obtain⟨-,-,x₀,k,hk2,hcard,hX⟩:=Qg (hsub A hAF) (hAP A hAF).1 (hAP A hAF).2.1;rw[hst] at hX
    exact⟨x₀,k,hk2,by rw[←hcard];exact (hAP A hAF).2.2.1,hX⟩)
   (fun A hA B hB hAB=>Qe hF (Za.mp hA).1 (Za.mp hB).1 hAB)
 calc (F.card:ℝ)
     = ∑ d∈Icc d₁ d₂,((F.filter (fun A=>apStep A=d)).card:ℝ):=by exact_mod_cast hpart
   _≤∑ d∈Icc d₁ d₂,(fInt (1/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ))*(N:ℝ)^2+8*(N:ℝ)) :=
       Finset.sum_le_sum hper
   _=(∑ d∈Icc d₁ d₂,fInt (1/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ)))*(N:ℝ)^2 +
       8*((d₂+1-d₁:ℕ):ℝ)*(N:ℝ):=by
       rw[Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul];ring

end Szabo272
