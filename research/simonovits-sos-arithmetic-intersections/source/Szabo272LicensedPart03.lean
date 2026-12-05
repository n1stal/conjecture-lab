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
public import Szabo272LicensedPart02

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Q0 (N:ℕ) (hN:1≤ N) :∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ)≤ log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ k hk ih =>
  rw[sum_Icc_succ_top (by omega)]
  have hkpos:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
  have hstep:(1:ℝ)/((k+1:ℕ):ℝ)≤ log ((k+1:ℕ):ℝ)-log (k:ℝ):=by
   have h1:1-(k:ℝ)/((k+1:ℕ):ℝ)=(1:ℝ)/((k+1:ℕ):ℝ):=by push_cast;field_simp;ring
   have h2:=Real.one_sub_inv_le_log_of_pos (div_pos (by positivity:(0:ℝ)<((k+1:ℕ):ℝ)) hkpos)
   rw[inv_div,h1,Real.log_div (by positivity) hkpos.ne'] at h2
   exact h2
  linarith
lemma Vc (a b:ℕ) (ha:1≤ a) :∑ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/(a:ℝ):=by
 rcases lt_or_ge b (a+1) with hlt|hge
 ·rw[Icc_eq_empty (by omega),Finset.sum_empty]
  positivity
 ·have hstep:∀ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/((d-1:ℕ):ℝ)-1/(d:ℝ):=by
   intro d hd;have hd1:=(Zb.mp hd).1
   have hdm:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw[Nat.cast_sub (by omega)];simp
   rw[hdm]
   have hdpos:(0:ℝ)<(d:ℝ):=by exact_mod_cast (by omega:0< d)
   have hdmpos:(0:ℝ)<(d:ℝ)-1:=by
    have:(2:ℝ)≤(d:ℝ):=by exact_mod_cast (by omega:2≤ d)
    linarith
   rw[div_sub_div _ _ hdmpos.ne' hdpos.ne',one_mul,mul_one,sub_sub_cancel]
   exact div_le_div_of_nonneg_left zero_le_one (mul_pos hdmpos hdpos) (by nlinarith)
  calc ∑ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2
      ≤ ∑ d∈Icc (a+1) b,(1/((d-1:ℕ):ℝ)-1/(d:ℝ)) :=Finset.sum_le_sum hstep
    _=1/(a:ℝ)-1/(b:ℝ):=by
        clear hstep
        induction b,hge using Nat.le_induction with
        | base=>simp
        | succ k hk ih =>
          rw[sum_Icc_succ_top (by omega),ih]
          simp only[Nat.add_sub_cancel];ring
    _≤1/(a:ℝ):=sub_le_self _ (by positivity)
lemma Xq (a b:ℕ) (ha:1≤ a) :∑ t∈Icc a b,(1:ℝ)/(2*(t:ℝ)+1)^2≤1/(2*(2*(a:ℝ)-1)):=by
 rcases lt_or_ge b a with hlt|hge
 ·rw[Icc_eq_empty (by omega),Finset.sum_empty]
  have ha1:(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
  have hpos:(0:ℝ)<2*(2*(a:ℝ)-1):=by linarith
  positivity
 ·have hstep:∀ t∈Icc a b,(1:ℝ)/(2*(t:ℝ)+1)^2 ≤1/(2*(2*(t:ℝ)-1))-1/(2*(2*(t:ℝ)+1)):=by
   intro t ht
   have ht1:(1:ℝ)≤(t:ℝ):=by exact_mod_cast (le_trans ha (Zb.mp ht).1)
   have hp1:(0:ℝ)<2*(t:ℝ)-1:=by linarith
   have hp2:(0:ℝ)<2*(t:ℝ)+1:=by linarith
   have hrhs:1/(2*(2*(t:ℝ)-1))-1/(2*(2*(t:ℝ)+1)) =1/((2*(t:ℝ)-1)*(2*(t:ℝ)+1)):=by field_simp;ring
   rw[hrhs]
   exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp1 hp2) (by nlinarith)
  calc ∑ t∈Icc a b,(1:ℝ)/(2*(t:ℝ)+1)^2
      ≤ ∑ t∈Icc a b,(1/(2*(2*(t:ℝ)-1))-1/(2*(2*(t:ℝ)+1))) :=Finset.sum_le_sum hstep
    _=1/(2*(2*(a:ℝ)-1))-1/(2*(2*(b:ℝ)+1)):=by
        clear hstep
        induction b,hge using Nat.le_induction with
        | base=>simp
        | succ k hk ih =>
          rw[sum_Icc_succ_top (by omega),ih]
          push_cast
          have:2*((k:ℝ)+1)-1=2*(k:ℝ)+1:=by ring
          rw[this];ring
    _≤1/(2*(2*(a:ℝ)-1)):=sub_le_self _ (by positivity)
lemma V0 (N:ℕ) :∑ d∈Icc 3 N,(1:ℝ)/(4*(d:ℝ)^2)≤1/10:=by
 have hdisj:Disjoint (Icc (3:ℕ) 10) (Icc (11:ℕ) N):=by
  rw[Zk];intro d h1 h2
  have:=(Zb.mp h1).2;have:=(Zb.mp h2).1;omega
 have hsub:Icc 3 N⊆Icc (3:ℕ) 10∪Icc (11:ℕ) N:=by intro d hd;simp only[Zb,Zd] at hd ⊢;omega
 have hfac:∀ s:Zf ℕ,∑ d∈s,(1:ℝ)/(4*(d:ℝ)^2) =(1/4:ℝ)*∑ d∈s,(1:ℝ)/(d:ℝ)^2:=by
  intro s;rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
 rw[hfac]
 have hfin:∑ d∈Icc (3:ℕ) 10,(1:ℝ)/(d:ℝ)^2 =1/9+1/16+1/25+1/36+1/49+1/64+1/81+1/100:=by simp[sum_Icc_succ_top];norm_num
 have htail:=Vc 10 N (by omega)
 have h1:∑ d∈Icc 3 N,(1:ℝ)/(d:ℝ)^2 ≤(∑ d∈Icc (3:ℕ) 10,(1:ℝ)/(d:ℝ)^2) +∑ d∈Icc (11:ℕ) N,(1:ℝ)/(d:ℝ)^2:=by
  rw[←Finset.sum_union hdisj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
 rw[hfin] at h1;norm_num at h1 htail ⊢;linarith
lemma Vo (a b:ℕ) (ha:1≤ a) :∑ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/((a:ℝ)+1/2):=by
 have hstep:∀ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/((d:ℝ)-1/2)-1/((d:ℝ)+1/2):=by
  intro d hd
  have hd1:(2:ℝ)≤(d:ℝ):=by exact_mod_cast (by have:=(Zb.mp hd).1;omega:2≤ d)
  have hp1:(0:ℝ)<(d:ℝ)-1/2:=by linarith
  have hp2:(0:ℝ)<(d:ℝ)+1/2:=by linarith
  have hp3:(0:ℝ)<(d:ℝ)^2:=by positivity
  rw[div_sub_div _ _ hp1.ne' hp2.ne',div_le_div_iff₀ hp3 (mul_pos hp1 hp2)];nlinarith
 have htel:∀ n:ℕ,∑ k∈range n,(1/((a+1+k:ℝ)-1/2)-1/((a+1+k:ℝ)+1/2)) =1/((a:ℝ)+1/2)-1/((a+n:ℝ)+1/2):=by
  intro n
  induction n with
  | zero=>simp
  | succ k ih =>
   rw[sum_range_succ,ih];push_cast;ring
 rcases lt_or_ge b (a+1) with hlt|hle
 ·have hemp:Icc (a+1) b=∅:=Icc_eq_empty (by omega)
  rw[hemp,Finset.sum_empty];positivity
 ·have hsum_le:=Finset.sum_le_sum hstep
  have hshift:∑ d∈Icc (a+1) b,(1/((d:ℝ)-1/2)-1/((d:ℝ)+1/2)) =∑ k∈range (b-a),(1/((a+1+k:ℝ)-1/2)-1/((a+1+k:ℝ)+1/2)):=by
   refine sum_nbij (fun d=>d-(a+1)) ?_ ?_ ?_ ?_
   ·intro d hd;simp only[Zb,mem_range] at hd ⊢;omega
   ·intro d₁ h₁ d₂ h₂ heq;simp only[Zc,Zb] at h₁ h₂;dsimp only at heq;omega
   ·intro k hk;simp only[Zc,mem_range] at hk
    exact⟨a+1+k,Zb.mpr ⟨by omega,by omega⟩,by dsimp only;omega⟩
   ·intro d hd
    have hd1:=(Zb.mp hd).1
    have heq:(a+1+(d-(a+1)):ℕ)=d:=by omega
    have heqR:(a:ℝ)+1+((d-(a+1):ℕ):ℝ)=(d:ℝ):=by exact_mod_cast heq
    rw[heqR]
  rw[hshift,htel] at hsum_le
  have hpos:(0:ℝ)≤1/((a:ℝ)+((b-a:ℕ):ℝ)+1/2):=by positivity
  linarith
lemma W3 (N:ℕ) :∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ)^2≤1645/1000:=by
 have hdisj:Disjoint (Icc (1:ℕ) 11) (Icc (12:ℕ) N):=by
  rw[Zk];intro d h1 h2
  have:=(Zb.mp h1).2;have:=(Zb.mp h2).1;omega
 have hsub:Icc 1 N⊆Icc (1:ℕ) 11∪Icc (12:ℕ) N:=by intro d hd;simp only[Zb,Zd] at hd ⊢;omega
 have hfin:∑ d∈Icc (1:ℕ) 11,(1:ℝ)/(d:ℝ)^2 =1/1+1/4+1/9+1/16+1/25+1/36+1/49+1/64+1/81+1/100+1/121:=by simp[sum_Icc_succ_top];norm_num
 have htail:=Vo 11 N (by omega)
 calc ∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ)^2
     ≤ ∑ d∈Icc (1:ℕ) 11∪Icc (12:ℕ) N,(1:ℝ)/(d:ℝ)^2 :=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
   _=(∑ d∈Icc (1:ℕ) 11,(1:ℝ)/(d:ℝ)^2) +
         ∑ d∈Icc (12:ℕ) N,(1:ℝ)/(d:ℝ)^2 :=
       Finset.sum_union hdisj
   _≤1645/1000:=by rw[hfin];norm_num at htail ⊢;linarith
lemma Xa (N:ℕ) :∑ d∈(Icc 1 N).filter Odd,(1:ℝ)/(d:ℝ)^2≤1235/1000:=by
 have hsub:(Icc 1 N).filter Odd ⊆
   (Icc (0:ℕ) N).image (fun t:ℕ=>2*t+1):=by
  intro d hd;obtain⟨hdI,⟨t,rfl⟩⟩:=Za.mp hd
  refine Zi.mpr ⟨t,Zb.mpr ⟨Nat.zero_le _,?_⟩,rfl⟩
  have:=(Zb.mp hdI).2;omega
 have hdisj:Disjoint (Icc (0:ℕ) 11) (Icc (12:ℕ) N):=by
  rw[Zk];intro t h1 h2
  have:=(Zb.mp h1).2;have:=(Zb.mp h2).1;omega
 have hsub2:Icc (0:ℕ) N⊆Icc (0:ℕ) 11∪Icc (12:ℕ) N:=by intro t ht;simp only[Zb,Zd] at ht ⊢;omega
 have hfin:∑ t∈Icc (0:ℕ) 11,(1:ℝ)/(2*(t:ℝ)+1)^2 =1/1+1/9+1/25+1/49+1/81+1/121+1/169+1/225+1/289+1/361 +1/441+1/529:=by simp[sum_Icc_succ_top];norm_num
 have htail:=Xq 12 N (by omega)
 calc ∑ d∈(Icc 1 N).filter Odd,(1:ℝ)/(d:ℝ)^2
     ≤ ∑ d∈(Icc (0:ℕ) N).image (fun t:ℕ=>2*t+1),(1:ℝ)/(d:ℝ)^2 :=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
   _=∑ t∈Icc (0:ℕ) N,(1:ℝ)/(2*(t:ℝ)+1)^2:=by
       rw[sum_image (fun a _ b _ hab=>by omega)]
       refine Finset.sum_congr rfl fun t _=>?_;push_cast;ring
   _≤∑ t∈Icc (0:ℕ) 11∪Icc (12:ℕ) N,(1:ℝ)/(2*(t:ℝ)+1)^2 :=
       sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _=>by positivity)
   _=(∑ t∈Icc (0:ℕ) 11,(1:ℝ)/(2*(t:ℝ)+1)^2) +
         ∑ t∈Icc (12:ℕ) N,(1:ℝ)/(2*(t:ℝ)+1)^2 :=
       Finset.sum_union hdisj
   _≤1235/1000:=by rw[hfin];norm_num at htail ⊢;linarith
lemma Xw (e:ℕ):(e+1)^5≤512*2^e:=by
 induction e with
 | zero=>norm_num
 | succ k ih =>
  rcases lt_or_ge k 10 with hk|hk
  ·interval_cases k <;> norm_num
  ·have h2:(k+2)^5≤2*(k+1)^5:=by
    have hz:((k+2:ℤ)^5)≤2*(k+1:ℤ)^5:=by
     have hk':(10:ℤ)≤(k:ℤ):=by exact_mod_cast hk
     have hfact:2*(k+1:ℤ)^5-(k+2:ℤ)^5 =(k-10:ℤ)*(k^4+10*k^3+80*k^2+740*k+7330)+73270:=by ring
     have hpos:(0:ℤ)≤(k:ℤ)^4+10*(k:ℤ)^3+80*(k:ℤ)^2+740*(k:ℤ)+7330:=by positivity
     nlinarith
    exact_mod_cast hz
   calc (k+1+1)^5=(k+2)^5:=rfl
     _≤2*(k+1)^5:=h2
     _≤2*(512*2^k):=Yd 2 ih
     _=512*2^(k+1):=by ring

end Szabo272
