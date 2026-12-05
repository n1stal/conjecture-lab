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
public import Szabo272LicensedPart25

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma V7 (N c m₁:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N) (hm1:1≤ m₁)
  (P1_c P1_nc:Zf (Zf ℕ))
  (hF:Zt N (P1_c∪P1_nc))
  (hP1c:∀ A∈P1_c,IsAP A/\2≤ A.card/\c∈A/\apStep A=1)
  (hP1nc:∀ A∈P1_nc,IsAP A/\2≤ A.card/\A⊆Icc 1 (c-1)/\m₁≤ A.card/\apStep A=1)
  (hne_nc:P1_nc.Nonempty) :
  let beta:ℝ:=(c:ℝ)/(N:ℝ)
  let y:ℝ:=1-beta
  let m1:ℝ:=(m₁:ℝ)/(N:ℝ)
  (P1_c.card:ℝ)+(P1_nc.card:ℝ) ≤ max (max (if 2*m1≤ beta then 1/4-m1^2/2 else 0)
        (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
     (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
        (m1*y+(max 0 (1-y-m1))^2/2))*(N:ℝ)^2 +
   10*(N:ℝ):=by
 classical
 intro beta y m1
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hc1:=(Zb.mp hc).1;have hcN:=(Zb.mp hc).2;set P1:=P1_c∪P1_nc
 have hIcc:∀ A∈P1,∃ L R:ℕ,1≤ L/\L≤ R/\R≤ N/\A=Icc L R:=by
  intro A hA;have hsubA:A⊆Icc 1 N:=Zy.mp (hF.1 hA)
  have hAP:IsAP A:=by rcases Zd.mp hA with h|h;exact (hP1c A h).1;exact (hP1nc A h).1
  have h2:2≤ A.card:=by rcases Zd.mp hA with h|h;exact (hP1c A h).2.1;exact (hP1nc A h).2.1
  have hst:apStep A=1:=by rcases Zd.mp hA with h|h;exact (hP1c A h).2.2.2;exact (hP1nc A h).2.2.2.2
  obtain⟨-,-,a,k,hk2,-,hX⟩:=Qg hsubA hAP h2;rw[hst] at hX
  have hmm:=Wa (by omega:1≤ k) (fun _=>Nat.zero_lt_one) hX
  have ha1:=(Zb.mp (hsubA hmm.1)).1;have hbN:=(Zb.mp (hsubA hmm.2.1)).2
  refine⟨a,a+(k-1),ha1,by omega,by simpa using hbN,?_⟩
  ext x;rw[hX x,Zb];constructor
  ·rintro⟨i,hi,rfl⟩;simp;omega
  ·intro ⟨h1,h2'⟩;exact⟨x-a,by omega,by simp;omega⟩
 let getL:Zf ℕ->ℕ:=fun A=>if hA:A∈P1 then (hIcc A hA).choose else 0
 let getR:Zf ℕ->ℕ:=fun A=>if hA:A∈P1 then (hIcc A hA).choose_spec.choose else 0
 have hLR:∀ A∈P1,1≤ getL A/\getL A≤ getR A/\getR A≤ N/\A=Icc (getL A) (getR A):=by intro A hA;simpa only [getL,getR,dif_pos hA] using (hIcc A hA).choose_spec.choose_spec
 have hinj_LR:Set.InjOn (fun A=>(getL A,getR A)) (P1:Set (Zf ℕ)):=by intro A hA B hB heq;have h1:getL A=getL B:=congrArg Prod.fst heq;have h2:getR A=getR B:=congrArg Prod.snd heq;rw[(hLR A (Zc.mp hA)).2.2.2,(hLR B (Zc.mp hB)).2.2.2,h1,h2]
 have hP1ne:P1.Nonempty:=hne_nc.mono Zs;obtain⟨A_h,hAh_mem,hAh_max⟩:=exists_max_image P1 getL hP1ne;set h_nat:=getL A_h
 have hh_in_all:∀ A∈P1,getL A≤ h_nat/\h_nat≤ getR A:=by
  intro A hA;have hle:getL A≤ h_nat:=hAh_max A hA
  refine⟨hle,?_⟩
  by_cases heq:A=A_h
  ·rw[heq];exact (hLR A_h hAh_mem).2.1
  ·obtain⟨l,hl,hl'⟩:=hF.2 (Zc.mpr hA) (Zc.mpr hAh_mem) heq
   obtain⟨z,_,_,hk,-,hX⟩:=Qn (A∩A_h) l hl hl'
   obtain⟨hzA,hzAh⟩:=Zn.mp ((hX z).mpr ⟨0,hk,by simp⟩)
   rw[(hLR A hA).2.2.2,Zb] at hzA;rw[(hLR A_h hAh_mem).2.2.2,Zb] at hzAh;omega
 have hh_lt_c:h_nat≤ c-1:=by
  obtain⟨A0,hA0⟩:=hne_nc
  have hR0:getR A0≤ c-1:=by
   have hsub0:=(hP1nc A0 hA0).2.2.1;have hA0P1:=Zg P1_c hA0;set l0:=getL A0;set r0:=getR A0
   have hm:r0∈A0:=by rw[(hLR A0 hA0P1).2.2.2];exact Zb.mpr ⟨(hLR A0 hA0P1).2.1,le_rfl⟩
   exact (Zb.mp (hsub0 hm)).2
  exact (hh_in_all A0 (Zg _ hA0)).2.trans hR0
 have hh1:1≤ h_nat:=(hLR A_h hAh_mem).1
 have hP1c_le:P1_c.card≤ h_nat*(N-c+1):=by
  have hmaps:Set.MapsTo (fun A=>(getL A,getR A)) (P1_c:Set (Zf ℕ))
    (((Icc 1 h_nat) ×ˢ (Icc c N):Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;have hA':=Zc.mp hA;have hAP1:=Ze P1_nc hA';obtain⟨h1,-,hRN,hAeq⟩:=hLR A hAP1;have hcR:c≤ getR A:=(Zb.mp (hAeq ▸ (hP1c A hA').2.2.1)).2
   exact Zc.mpr (Zh.mpr
    ⟨Zb.mpr ⟨h1,(hh_in_all A hAP1).1⟩,Zb.mpr ⟨hcR,hRN⟩⟩)
  exact (card_le_card_of_injOn _ hmaps (hinj_LR.mono (Finset.coe_subset.mpr Zr))).trans
   (by rw[card_product,Nat.card_Icc,Nat.card_Icc];apply Nat.mul_le_mul <;> omega)
 set a:=h_nat-1;set b:=c-1-h_nat;set m':=m₁-1
 let PairSet:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun p=>m'≤ p.1+p.2)
 have hP1nc_le:P1_nc.card≤ PairSet.card:=by
  have hmaps:Set.MapsTo (fun A=>(h_nat-getL A,getR A-h_nat)) (P1_nc:Set (Zf ℕ))
    (PairSet:Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;have hA':=Zc.mp hA;have hAP1:=Zg P1_c hA';obtain⟨h1,hLR',-,hAeq⟩:=hLR A hAP1;obtain⟨hLh,hhR⟩:=hh_in_all A hAP1
   have hR_le:getR A≤ c-1:=by
    set rA:=getR A
    have hm:rA∈A:=by rw[hAeq];exact Zb.mpr ⟨hLR',le_rfl⟩
    exact (Zb.mp ((hP1nc A hA').2.2.1 hm)).2
   have hsz:m₁≤ getR A-getL A+1:=by
    have:=(hP1nc A hA').2.2.2.1;rw[hAeq,Nat.card_Icc] at this;omega
   exact Zc.mpr (Za.mpr ⟨Zh.mpr
    ⟨Zb.mpr ⟨Nat.zero_le _,by dsimp only[a];omega⟩,Zb.mpr ⟨Nat.zero_le _,by dsimp only[b];omega⟩⟩,by dsimp only[m'];omega⟩)
  have hinj:Set.InjOn (fun A=>(h_nat-getL A,getR A-h_nat)) (P1_nc:Set (Zf ℕ)):=by
   intro A hA B hB heq;have hAP1:=Zg P1_c (Zc.mp hA);have hBP1:=Zg P1_c (Zc.mp hB);obtain⟨hLA,hRA⟩:=hh_in_all A hAP1;obtain⟨hLB,hRB⟩:=hh_in_all B hBP1;have e1:h_nat-getL A=h_nat-getL B:=congrArg Prod.fst heq;have e2:getR A-h_nat=getR B-h_nat:=congrArg Prod.snd heq
   have hpair:(getL A,getR A)=(getL B,getR B):=Prod.ext (by omega) (by omega)
   exact hinj_LR (Zc.mpr hAP1) (Zc.mpr hBP1) hpair
  exact card_le_card_of_injOn _ hmaps hinj
 set h:ℝ:=(h_nat:ℝ)/(N:ℝ)
 have hy_eq:y=((N-c:ℕ):ℝ)/(N:ℝ):=by dsimp only[y,beta];rw[Nat.cast_sub hcN];field_simp
 have hP1c_R:(P1_c.card:ℝ)≤ h*y*(N:ℝ)^2+(N:ℝ):=by
  have h1:(P1_c.card:ℝ)≤(h_nat:ℝ)*(((N-c:ℕ):ℝ)+1):=by
   have:P1_c.card≤ h_nat*((N-c)+1):=hP1c_le
   exact_mod_cast this
  have hhN:(h_nat:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:h_nat≤ N)
  have h2:h*y*(N:ℝ)^2=(h_nat:ℝ)*((N-c:ℕ):ℝ):=by rw[hy_eq];dsimp only[h];field_simp
  linarith
 have hP1nc_R:(P1_nc.card:ℝ)≤(PairSet.card:ℝ):=by exact_mod_cast hP1nc_le
 have hmain:=V5 N c m₁ h_nat hN hc1 hcN hm1 hh1 hh_lt_c;dsimp only at hmain
 have hmain':h*y*(N:ℝ)^2+(PairSet.card:ℝ) ≤ max (max (if 2*m1≤ beta then 1/4-m1^2/2 else 0)
        (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
     (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
        (m1*y+(max 0 (1-y-m1))^2/2))*(N:ℝ)^2 +
   8*(N:ℝ):=hmain
 linarith
lemma Wb {L m₁ m₂:ℝ} (h0:0≤ m₁) (h12:m₁≤ m₂) (hL:0≤ L) :fInt L m₂≤ fInt L m₁:=by
 unfold fInt
 split_ifs <;> nlinarith
lemma W9 {L m:ℝ} (hm:0≤ m) (h:L≤ m):fInt L m=0:=by
 unfold fInt
 split_ifs with h1 h2
 ·rfl
 ·have hm0:m=0:=by linarith
  have hL0:L=0:=by linarith
  rw[hm0,hL0];ring
 ·have:L=m:=by linarith
  rw[this];ring
lemma X0 {L m₁ m₂:ℝ} (h12:m₁≤ m₂) (h2:m₂≤1) (hL1:L≤1) :(m₁-m₁^2/2)+fInt L m₁≤(m₂-m₂^2/2)+fInt L m₂:=by
 unfold fInt
 split_ifs <;> nlinarith
noncomputable def pnc3Sum (m:ℝ):ℝ :=∑ d∈Icc (3:ℕ) 11,fInt (1/(d:ℝ)) m
lemma Ki {m₁ m₂:ℝ} (h0:0≤ m₁) (h12:m₁≤ m₂) :pnc3Sum m₂≤ pnc3Sum m₁:=by
 unfold pnc3Sum
 refine Finset.sum_le_sum fun d hd=>Wb h0 h12 (by positivity)
lemma Ww {m:ℝ} (hm:1/3≤ m):pnc3Sum m=0:=by
 unfold pnc3Sum
 refine Finset.sum_eq_zero fun d hd=>W9 (by linarith) ?_
 have hd3:(3:ℝ)≤(d:ℝ):=by exact_mod_cast (Zb.mp hd).1
 have h1:(1:ℝ)/(d:ℝ)≤1/3:=one_div_le_one_div_of_le (by norm_num) hd3
 linarith
lemma Vp :∑ d∈Icc (2:ℕ) 5,fInt (1/(d:ℝ)) (19/100)≤57/1000:=by
 simp only[sum_Icc_succ_top (by decide:2≤3),sum_Icc_succ_top (by decide:2≤4),sum_Icc_succ_top (by decide:2≤5),Icc_self,Finset.sum_singleton]
 unfold fInt;norm_num
lemma Kg :∑ d∈Icc (3:ℕ) 5,fInt (1/(d:ℝ)) (19/100)≤13/1000:=by
 simp only[sum_Icc_succ_top (by decide:3≤4),sum_Icc_succ_top (by decide:3≤5),Icc_self,Finset.sum_singleton]
 unfold fInt;norm_num
lemma Vx {m:ℝ} (h0:0≤ m) (h1:m≤19/100) :(m-m^2/2)+(1-m)^2/4+129/800≤1/2:=by
 nlinarith
lemma Vw (d₀:ℕ) (hd₀:d₀∈Icc 2 5) {mb y g:ℝ}
  (hmb:19/100≤ mb) (hy:0≤ y) (hg:0≤ g)
  (hpack:(d₀:ℝ)*mb+y≤ if d₀=2 then 1 else 101/100) :
  let core:=max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2))
          (y-y^2-g*y)
  core+129/800≤1/2 ∨
  (d₀=2/\core+(645/1000)*(1-y)*y+57/1000≤1/2):=by
 intro core
 have hmem:d₀=2\/d₀=3\/d₀=4\/d₀=5:=by have h:=Zb.mp hd₀;omega
 have hy_sub:y-y^2-g*y≤ y-y^2:=by nlinarith
 have hA_le:max 0 (((d₀:ℝ)-1)*y-g)≤((d₀:ℝ)-1)*y:=by
  have:(1:ℝ)≤(d₀:ℝ):=by exact_mod_cast (by have:=(Zb.mp hd₀).1;omega:1≤ d₀)
  exact max_le (by nlinarith) (by linarith)
 have hA_sq:(max 0 (((d₀:ℝ)-1)*y-g))^2≤(((d₀:ℝ)-1)*y)^2 :=pow_le_pow_left₀ (Ym _ _) hA_le 2
 rcases hmem with rfl|rfl|rfl|rfl
 ·norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y):=by dsimp only[core];norm_num
  by_cases hmb36:mb≤36/100
  ·left
   have h1:(mb-mb^2/2)+(max 0 (y-g))^2/6+129/800≤1/2:=by nlinarith[sq_nonneg (mb-36/100)]
   have h2:(y-y^2-g*y)+129/800≤1/2:=by nlinarith[sq_nonneg (y-1/2)]
   rw[hcore_eq]
   have hmax:max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y)≤1/2-129/800 :=max_le (by linarith) (by linarith)
   linarith
  ·right;refine⟨rfl,?_⟩
   push Not at hmb36
   have h1:(mb-mb^2/2)+(max 0 (y-g))^2/6+(645/1000)*(1-y)*y+57/1000≤1/2:=by nlinarith[sq_nonneg (mb-1/2),sq_nonneg (y-28/100)]
   have h2:(y-y^2-g*y)+(645/1000)*(1-y)*y+57/1000≤1/2:=by nlinarith[sq_nonneg (y-28/100)]
   rw[hcore_eq]
   have hmax:max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y) ≤1/2-((645/1000)*(1-y)*y+57/1000) :=max_le (by linarith) (by linarith)
   linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (2*y-g))^2/10) (y-y^2-g*y):=by dsimp only[core];norm_num
  have h1:(mb-mb^2/2)+(max 0 (2*y-g))^2/10+129/800≤1/2:=by nlinarith
  have h2:(y-y^2-g*y)+129/800≤1/2:=by nlinarith[sq_nonneg (y-1/2)]
  rw[hcore_eq]
  have:max ((mb-mb^2/2)+(max 0 (2*y-g))^2/10) (y-y^2-g*y)≤1/2-129/800 :=max_le (by linarith) (by linarith)
  linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (3*y-g))^2/14) (y-y^2-g*y):=by dsimp only[core];norm_num
  have h1:(mb-mb^2/2)+(max 0 (3*y-g))^2/14+129/800≤1/2:=by nlinarith
  have h2:(y-y^2-g*y)+129/800≤1/2:=by nlinarith[sq_nonneg (y-1/2)]
  rw[hcore_eq]
  have:max ((mb-mb^2/2)+(max 0 (3*y-g))^2/14) (y-y^2-g*y)≤1/2-129/800 :=max_le (by linarith) (by linarith)
  linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (4*y-g))^2/18) (y-y^2-g*y):=by dsimp only[core];norm_num
  have h1:(mb-mb^2/2)+(max 0 (4*y-g))^2/18+129/800≤1/2:=by nlinarith
  have h2:(y-y^2-g*y)+129/800≤1/2:=by nlinarith[sq_nonneg (y-1/2)]
  rw[hcore_eq]
  have:max ((mb-mb^2/2)+(max 0 (4*y-g))^2/18) (y-y^2-g*y)≤1/2-129/800 :=max_le (by linarith) (by linarith)
  linarith

end Szabo272
