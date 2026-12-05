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
public import Szabo272LicensedPart33

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vg :∀ᶠ N:ℕ in Filter.atTop,(Erdos272.maxArithInterCard N:ℝ)≤(N:ℝ)^2/2+100*(N:ℝ)^((5:ℝ)/3):=by
 classical
 have h1:∀ᶠ N:ℕ in Filter.atTop,1000≤ N:=Filter.eventually_ge_atTop 1000;have h2:∀ᶠ N:ℕ in Filter.atTop,5100^3≤ N:=Filter.eventually_ge_atTop (5100^3);have h3:=X3
 have h4:=Wr (ε:=(1:ℝ)/10) (by norm_num)
 have h5:=Qi (a:=(6:ℝ)/5) (b:=(5:ℝ)/3) (C:=50) (by norm_num)
 have h6:=Qi (a:=(7:ℝ)/5) (b:=(5:ℝ)/3) (C:=8*(512:ℝ)^6/10) (by norm_num)
 have h7:=Qi (a:=(1:ℝ)) (b:=(5:ℝ)/3) (C:=1) (by norm_num)
 have h8:=Qi (a:=(5:ℝ)/3) (b:=(2:ℝ)) (C:=3000) (by norm_num)
 filter_upwards [h1,h2,h3,h4,h5,h6,h7,h8] with N hN1000 hN5100 hempty hlog h65 h75 h15 h532
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hneS:{(#A:ℕ)|(A:Zf (Zf ℕ)) (_:Zt N A)}.Nonempty :=⟨0,∅,⟨Finset.empty_subset _,by simp⟩,rfl⟩
 have hbddS:BddAbove {(#A:ℕ)|(A:Zf (Zf ℕ)) (_:Zt N A)}:=by
  refine⟨((Icc 1 N).powerset).card,?_⟩
  rintro _ ⟨A,hA,rfl⟩;exact Zm hA.1
 obtain⟨F,hF,hFcard⟩:=Nat.sSup_mem hneS hbddS;change F.card=Erdos272.maxArithInterCard N at hFcard;rw[←hFcard];set s:=Nat.ceil ((N:ℝ)^((2:ℝ)/3))
 set F_small:=F.filter (fun S=>S.card≤1)
 set P_big:=F.filter (fun S=>2≤ S.card/\IsAP S)
 set Q_small:=F.filter (fun S=>2≤ S.card/\¬ IsAP S/\S.card< s)
 set Q_large:=F.filter (fun S=>2≤ S.card/\¬ IsAP S/\s≤ S.card)
 have hpart:(F.card:ℝ)=(F_small.card:ℝ)+(P_big.card:ℝ)+(Q_small.card:ℝ)+(Q_large.card:ℝ):=by
  have hd12:Disjoint F_small P_big:=by
   rw[Zk];intro S h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2.1;omega
  have hd123:Disjoint (F_small∪P_big) Q_small:=by
   rw[Zk];intro S h1 h2;have hq:=(Za.mp h2).2
   rcases Zd.mp h1 with h|h
   ·have:=(Za.mp h).2;omega
   ·exact hq.2.1 (Za.mp h).2.2
  have hd1234:Disjoint (F_small∪P_big∪Q_small) Q_large:=by
   rw[Zk];intro S h1 h2;have hq:=(Za.mp h2).2
   rcases Zd.mp h1 with h12|h3
   ·rcases Zd.mp h12 with h1'|h2'
    ·have:=(Za.mp h1').2;omega
    ·exact hq.2.1 (Za.mp h2').2.2
   ·have:=(Za.mp h3).2.2.2;omega
  have hu:F=F_small∪P_big∪Q_small∪Q_large:=by
   ext S;simp only[F_small,P_big,Q_small,Q_large,Zd,Za]
   constructor
   ·intro hS
    by_cases hle1:S.card≤1
    ·exact Or.inl (Or.inl (Or.inl ⟨hS,hle1⟩))
    ·by_cases hap:IsAP S
     ·exact Or.inl (Or.inl (Or.inr ⟨hS,by omega,hap⟩))
     ·by_cases hlt:S.card< s
      ·exact Or.inl (Or.inr ⟨hS,by omega,hap,hlt⟩)
      ·exact Or.inr ⟨hS,by omega,hap,by omega⟩
   ·rintro (((⟨hS,_⟩|⟨hS,_⟩)|⟨hS,_⟩)|⟨hS,_⟩) <;> exact hS
  rw[hu,Zq hd1234,Zq hd123,Zq hd12];push_cast;ring
 have hsmall_bd:(F_small.card:ℝ)≤(N:ℝ)+1:=by
  exact_mod_cast Kh N F_small
   (fun S hS=>Zy.mp (hF.1 (Za.mp hS).1))
   (fun S hS=>(Za.mp hS).2)
 have hs_ge5100:5100≤ s:=by
  refine Nat.le_ceil _ |> le_trans ?_ |> Nat.cast_le.mp
  have h1:((5100:ℝ)^(3:ℕ))≤(N:ℝ):=by exact_mod_cast hN5100
  have h2:(5100:ℝ)=((5100:ℝ)^(3:ℕ))^((1:ℝ)/3):=by
   rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num)];norm_num
  have h3:(5100:ℝ)≤(N:ℝ)^((1:ℝ)/3):=by
   rw[h2];exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h4:(N:ℝ)^((1:ℝ)/3)≤(N:ℝ)^((2:ℝ)/3) :=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  linarith
 have hQlarge_bd:(Q_large.card:ℝ)≤70*(N:ℝ)^((5:ℝ)/3):=by
  have hraw:=Xs N s hs_ge5100 Q_large
   (Qd hF (Zl _ _))
   (fun S hS=>(Za.mp hS).2.2.1)
   (fun S hS=>(Za.mp hS).2.2.2)
  have hs_lb:(N:ℝ)^((2:ℝ)/3)≤(s:ℝ):=Nat.le_ceil _
  have hs_sq:(N:ℝ)^((4:ℝ)/3)≤(s:ℝ)^2:=by
   have h1:=pow_le_pow_left₀ (by positivity) hs_lb 2
   have h2:((N:ℝ)^((2:ℝ)/3))^2=(N:ℝ)^((4:ℝ)/3):=by rw[←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
   linarith
  have hdiv:70*(N:ℝ)^3/(s:ℝ)^2≤70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3) :=div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq
  have hrpow:70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3)=70*(N:ℝ)^((5:ℝ)/3):=by have h3:(N:ℝ)^(3:ℕ)=(N:ℝ)^(3:ℝ):=(Real.rpow_natCast _ _).symm;rw[h3,mul_div_assoc,←Real.rpow_sub hNpos];norm_num
  linarith
 have hN53_nn:(0:ℝ)≤(N:ℝ)^((5:ℝ)/3):=by positivity
 have herr_small:(N:ℝ)+1≤10*(N:ℝ)^((5:ℝ)/3):=by
  rw[one_mul,Real.rpow_one] at h15
  have hNge1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN1
  linarith only[h15,hNge1,hN53_nn]
 have herr_log:500*(N:ℝ)*(log (N:ℝ)+2)^2≤10*(N:ℝ)^((5:ℝ)/3):=by
  have hlog_nn:0≤ log (N:ℝ)+2:=by
   have:=Real.log_nonneg (by exact_mod_cast hN1:(1:ℝ)≤(N:ℝ));linarith
  have hsq:(log (N:ℝ)+2)^2≤((N:ℝ)^((1:ℝ)/10))^2 :=pow_le_pow_left₀ hlog_nn hlog 2
  have h15':((N:ℝ)^((1:ℝ)/10))^2=(N:ℝ)^((1:ℝ)/5):=by rw[←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
  have h65':(N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((6:ℝ)/5):=by
   calc (N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^(1:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[Real.rpow_one]
     _=(N:ℝ)^((1:ℝ)+1/5):=(Real.rpow_add hNpos _ _).symm
     _=(N:ℝ)^((6:ℝ)/5):=by norm_num
  have hmul:(N:ℝ)*(log (N:ℝ)+2)^2≤(N:ℝ)^((6:ℝ)/5):=by
   calc (N:ℝ)*(log (N:ℝ)+2)^2
       ≤ (N:ℝ)*((N:ℝ)^((1:ℝ)/10))^2:=Zp hsq hNpos.le
     _=(N:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[h15']
     _=(N:ℝ)^((6:ℝ)/5):=h65'
  linarith
 have herr_75:8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)≤10*(N:ℝ)^((5:ℝ)/3):=by linarith
 by_cases hstar:∃ c∈Icc 1 N,∀ S∈Q_small,c∈S
 ·obtain⟨c,hc,hc_all⟩:=hstar
  set P_c:=P_big.filter (fun A=>c∈A)
  set P_nc:=P_big.filter (fun A=>c∉A)
  have hPbig_part:(P_big.card:ℝ)=(P_c.card:ℝ)+(P_nc.card:ℝ):=by
   have hd:Disjoint P_c P_nc:=by rw[Zk];intro A h1 h2;exact (Za.mp h2).2 (Za.mp h1).2
   have hu:P_big=P_c∪P_nc:=by
    ext A;simp only[P_c,P_nc,Zd,Za]
    by_cases hcA:c∈A <;> simp[hcA]
   rw[hu,Zq hd,Nat.cast_add]
  have hdisjQP:Disjoint Q_small P_c:=by rw[Zk];intro S h1 h2;exact (Za.mp h1).2.2.1 (Za.mp (Za.mp h2).1).2.2
  have hdisjQN:Disjoint Q_small P_nc:=by rw[Zk];intro S h1 h2;exact (Za.mp h1).2.2.1 (Za.mp (Za.mp h2).1).2.2
  have hdisjPN:Disjoint P_c P_nc:=by rw[Zk];intro A h1 h2;exact (Za.mp h2).2 (Za.mp h1).2
  have hsub3:Zt N (Q_small∪P_c∪P_nc) :=Qd hF (Zu
    (Zu (Zl _ _)
     ((Zl _ _).trans (Zl _ _)))
    ((Zl _ _).trans (Zl _ _)))
  have hst:=Vb N c hN1000 hc Q_small P_c P_nc hsub3
   hdisjQP hdisjQN hdisjPN
   (fun S hS=>⟨(Za.mp hS).2.2.1,hc_all S hS⟩)
   (fun A hA=>by
    obtain⟨hA',hcA⟩:=Za.mp hA;exact⟨(Za.mp hA').2.2,(Za.mp hA').2.1,hcA⟩)
   (fun A hA=>by
    obtain⟨hA',hncA⟩:=Za.mp hA;exact⟨(Za.mp hA').2.2,(Za.mp hA').2.1,hncA⟩)
  linarith only[hpart,hPbig_part,hsmall_bd,hQlarge_bd,hst,herr_small,herr_log,herr_75]
 ·push Not at hstar
  have hQsmall_bd:=hempty Q_small (Qd hF (Zl _ _))
   (fun S hS=>⟨(Za.mp hS).2.2.1,(Za.mp hS).2.2.2⟩) hstar
  have hPbig_bd:=X9 N hN1 P_big (Qd hF (Zl _ _))
   (fun A hA=>⟨(Za.mp hA).2.2,(Za.mp hA).2.1⟩)
  have hlog_ge:(1:ℝ)≤ log (N:ℝ)+2:=by
   have:=Real.log_nonneg (by exact_mod_cast hN1:(1:ℝ)≤(N:ℝ));linarith
  have hLsq':log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only[hlog_ge]
  have h12log:12*(N:ℝ)*(log (N:ℝ)+2)≤10*(N:ℝ)^((5:ℝ)/3):=by
   have:12*(N:ℝ)*(log (N:ℝ)+2)≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only[hNpos,hLsq']
   linarith only[this,herr_log]
  have h53_le:(N:ℝ)^((5:ℝ)/3)≤(N:ℝ)^2/3000:=by rw[Real.rpow_two] at h532;linarith only[h532]
  linarith only[hpart,hsmall_bd,hPbig_bd,hQsmall_bd,hQlarge_bd,herr_small,h12log,h53_le,hN53_nn]
end Szabo272
