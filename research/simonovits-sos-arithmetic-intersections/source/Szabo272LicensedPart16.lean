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
public import Szabo272LicensedPart15
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Xv (N k T:ℕ)
  (hN_big:10^12≤ N)
  (h310:(10^22:ℝ)*(N:ℝ)^((1:ℝ)/10)≤(N:ℝ)^((3:ℝ)/10))
  (h195:(10^42:ℝ)*(N:ℝ)^((195:ℝ)/100)≤(N:ℝ)^2)
  (hlog20:log (N:ℝ)+2≤(N:ℝ)^((1:ℝ)/20))
  (hk_lb:(N:ℝ)^((1:ℝ)/2)/20000≤(k:ℝ))
  (hk_big:5100≤ k)
  (hT_pos:1≤ T)
  (hT_bd:∀ L∈Icc 1 N,L.divisors.card≤ T)
  (hT_ub:(T:ℝ)≤(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5)+1)
  (Q'':Zf (Zf ℕ))
  (hQ''_sub:Zt N Q'')
  (hQ''_k:∀ S∈Q'',k≤ S.card) :
  ((Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\4*T*Qc S+8≤ S.card)).card:ℝ) ≤(5/1000:ℝ)*(N:ℝ)^2 ∧
  ((Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\¬ (4*T*Qc S+8≤ S.card))).card:ℝ) ≤(5/1000:ℝ)*(N:ℝ)^2:=by
 have hN1:1≤ N:=by omega
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hN15:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/5):=by
  have hr1:(N:ℝ)^((3:ℝ)/10)=(N:ℝ)^((1:ℝ)/5)*(N:ℝ)^((1:ℝ)/10):=by rw[←Real.rpow_add hN_pos];norm_num
  rw[hr1] at h310
  exact le_of_mul_le_mul_right h310 (by positivity)
 have hsub_ai:∀ (F:Zf (Zf ℕ)),F⊆Q''->Zt N F:=fun F hF =>
  ⟨hF.trans hQ''_sub.1,fun S hS T' hT' hST =>
   hQ''_sub.2 (Zc.mpr (hF (Zc.mp hS)))
    (Zc.mpr (hF (Zc.mp hT'))) hST⟩
 set Q_rA:=Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\4*T*Qc S+8≤ S.card)
 set Q_rB:=Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\¬ (4*T*Qc S+8≤ S.card))
 constructor
 ·have hnat:=Qr N (k*(k-1)*k) 24 Q_rA
   (hsub_ai Q_rA (Zl _ _)) fun S hS=>by
    obtain⟨hSQ'',-,hcond⟩:=Za.mp hS;have hkm:k≤ S.card:=hQ''_k S hSQ'';have hsubS:S⊆Icc 1 N:=Zy.mp (hQ''_sub.1 hSQ'');have hrA:=X6 N T S hsubS hT_bd hcond;exact (Nat.mul_le_mul (Nat.mul_le_mul hkm (Nat.sub_le_sub_right hkm 1)) hkm).trans hrA
  have hN3:6*(Q_rA.card*(k*(k-1)*k))≤24*N^3:=by
   calc 6*(Q_rA.card*(k*(k-1)*k))≤6*(24*N.choose 3):=Yd 6 hnat
     _=24*(6*N.choose 3):=by ring
     _≤24*N^3:=Yd 24 (Wq N)
  have hR:6*(Q_rA.card:ℝ)*((k:ℝ)*((k:ℝ)-1)*(k:ℝ))≤24*(N:ℝ)^3:=by
   have:((6*(Q_rA.card*(k*(k-1)*k)):ℕ):ℝ)≤((24*N^3:ℕ):ℝ):=by exact_mod_cast hN3
   push_cast [Nat.cast_sub (by omega:1≤ k)] at this;linarith
  have hk3_lb:(N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)≤(k:ℝ)*((k:ℝ)-1)*(k:ℝ):=by
   have hk2:(k:ℝ)/2≤(k:ℝ)-1:=by
    have hk5:(5100:ℝ)≤(k:ℝ):=by exact_mod_cast hk_big
    linarith
   have hk_cube:((N:ℝ)^((1:ℝ)/2)/20000)^3≤(k:ℝ)^3 :=pow_le_pow_left₀ (by positivity) hk_lb 3
   have hr32:((N:ℝ)^((1:ℝ)/2))^3=(N:ℝ)^((3:ℝ)/2):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
   have h1:(k:ℝ)^3/2≤(k:ℝ)*((k:ℝ)-1)*(k:ℝ):=by nlinarith[sq_nonneg (k:ℝ)]
   have h2:((N:ℝ)^((1:ℝ)/2)/20000)^3=(N:ℝ)^((3:ℝ)/2)/(8*10^12:ℝ):=by rw[div_pow,hr32];norm_num
   linarith
  have hdom:24*(N:ℝ)^3≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)):=by
   have hN12:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/2) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
   have hr72:(N:ℝ)^2*(N:ℝ)^((3:ℝ)/2)=(N:ℝ)^3*(N:ℝ)^((1:ℝ)/2):=by have h2':(N:ℝ)^2=(N:ℝ)^(2:ℝ):=(Real.rpow_natCast _ 2).symm;have h3':(N:ℝ)^3=(N:ℝ)^(3:ℝ):=(Real.rpow_natCast _ 3).symm;rw[h2',h3',←Real.rpow_add hN_pos,←Real.rpow_add hN_pos];norm_num
   have hle:(10^22:ℝ)*(N:ℝ)^3≤(N:ℝ)^2*(N:ℝ)^((3:ℝ)/2):=by
    rw[hr72,mul_comm];exact Zp hN12 (by positivity)
   have hre:6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)) =(3/(16*10^14:ℝ))*((N:ℝ)^2*(N:ℝ)^((3:ℝ)/2)):=by ring
   have hc:(24:ℝ)≤(3/(16*10^14:ℝ))*(10^22:ℝ):=by norm_num
   have hN3nn:(0:ℝ)≤(N:ℝ)^3:=pow_nonneg hN_pos.le 3
   calc 24*(N:ℝ)^3
       ≤ ((3/(16*10^14:ℝ))*(10^22:ℝ))*(N:ℝ)^3:=Zo hc hN3nn
     _=(3/(16*10^14:ℝ))*((10^22:ℝ)*(N:ℝ)^3):=by ring
     _≤(3/(16*10^14:ℝ))*((N:ℝ)^2*(N:ℝ)^((3:ℝ)/2)):=Zp hle (by positivity)
     _=6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)):=hre.symm
  have hstep:6*(Q_rA.card:ℝ)*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)) ≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)):=by
   have hle1:=Zp hk3_lb (show (0:ℝ)≤6*(Q_rA.card:ℝ) by positivity)
   linarith
  exact le_of_mul_le_mul_right (by linarith:(Q_rA.card:ℝ)*(6*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ))) ≤((5/1000:ℝ)*(N:ℝ)^2)*(6*((N:ℝ)^((3:ℝ)/2)/(16*10^12:ℝ)))) (by positivity)
 ·set p_min:=(k-8)/(4*T)
  have hN310_big:(10^22:ℝ)≤(N:ℝ)^((3:ℝ)/10):=by
   have:(1:ℝ)≤(N:ℝ)^((1:ℝ)/10):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
   nlinarith
  have hp_min_lb:(N:ℝ)^((3:ℝ)/10)/(10^15:ℝ)≤(p_min:ℝ):=by
   have hk8:(N:ℝ)^((1:ℝ)/2)/40000≤((k-8:ℕ):ℝ):=by
    rw[Nat.cast_sub (by omega)]
    have hk5:(5100:ℝ)≤(k:ℝ):=by exact_mod_cast hk_big
    push_cast;linarith
   have hT_le:(4*T:ℝ)≤8*(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5):=by
    have:(1:ℝ)≤(N:ℝ)^((1:ℝ)/5):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    linarith
   have hdiv_lb:((k-8:ℕ):ℝ)/(4*T:ℝ)-1≤(p_min:ℝ):=by
    have h1:(k-8)<(p_min+1)*(4*T):=by
     rw[mul_comm];exact Nat.lt_mul_div_succ (k-8) (by omega:0<4*T)
    have h1R:((k-8:ℕ):ℝ)≤((p_min:ℝ)+1)*(4*(T:ℝ)):=by exact_mod_cast le_of_lt h1
    have h4T_pos:(0:ℝ)<4*(T:ℝ):=by positivity
    have:=(div_le_iff₀ h4T_pos).mpr h1R
    linarith
   have hratio:(N:ℝ)^((3:ℝ)/10)/(5*10^14:ℝ)≤((k-8:ℕ):ℝ)/(4*T:ℝ):=by
    rw[div_le_div_iff₀ (by positivity) (by positivity)]
    have hr5:(N:ℝ)^((3:ℝ)/10)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((1:ℝ)/2):=by rw[←Real.rpow_add hN_pos];norm_num
    have hle1:(N:ℝ)^((3:ℝ)/10)*(4*(T:ℝ)) ≤8*(512:ℝ)^3*(N:ℝ)^((1:ℝ)/2):=by
     calc (N:ℝ)^((3:ℝ)/10)*(4*(T:ℝ))
         ≤ (N:ℝ)^((3:ℝ)/10)*(8*(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5)) :=Zp hT_le (by positivity)
       _=8*(512:ℝ)^3*((N:ℝ)^((3:ℝ)/10)*(N:ℝ)^((1:ℝ)/5)):=by ring
       _=8*(512:ℝ)^3*(N:ℝ)^((1:ℝ)/2):=by rw[hr5]
    have h8512:8*(512:ℝ)^3≤(5*10^14:ℝ)/40000:=by norm_num
    nlinarith
   linarith
  have hNlog2_ub:(Nat.log 2 (2*N)+1:ℝ)≤2*(N:ℝ)^((1:ℝ)/20):=by
   have h2le:(2:ℝ)^(Nat.log 2 (2*N))≤(2*N:ℝ):=by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega:2*N≠0)
   have hlog:(Nat.log 2 (2*N):ℝ)*log 2≤ log (2*(N:ℝ)):=by
    have h1:=Real.log_le_log (by positivity) h2le
    rw[Real.log_pow] at h1;exact h1
   have hlog2:(1/2:ℝ)≤ log 2:=by
    have h:=Real.exp_one_lt_d9
    have h2:Real.exp (1/2:ℝ)≤2:=by
     have hsq:(Real.exp (1/2:ℝ))^2=Real.exp 1:=by rw[←Real.exp_nat_mul];norm_num
     nlinarith[Real.exp_pos (1/2:ℝ)]
    have h3:=Real.log_le_log (Real.exp_pos _) h2;rwa[Real.log_exp] at h3
   have hlog2N:log (2*(N:ℝ))=log 2+log (N:ℝ) :=Real.log_mul (by norm_num) (ne_of_gt hN_pos)
   have hlog2_le1:log 2≤1:=by
    have:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith
   nlinarith
  have hp_min_3M:3000000≤ p_min:=by
   have:(3000000:ℝ)≤(p_min:ℝ):=by linarith
   exact_mod_cast this
  have hnat:=Qr N (k*p_min^2) (12000*(Nat.log 2 (2*N)+1)) Q_rB
   (hsub_ai Q_rB (Zl _ _)) fun S hS=>by
    obtain⟨hSQ'',hrough',hltT⟩:=Za.mp hS;have hkm:k≤ S.card:=hQ''_k S hSQ'';have hsubS:S⊆Icc 1 N:=Zy.mp (hQ''_sub.1 hSQ'')
    have hp_ge_pmin:p_min≤ Qc S:=by
     have h1:k-8<(Qc S)*(4*T):=by
      have:4*T*Qc S=Qc S*(4*T):=mul_comm _ _
      omega
     exact (Nat.div_le_iff_le_mul_add_pred (by omega:0<4*T)).mpr (by omega)
    have hrough_p:100*Qc S≤99*S.card:=by omega
    have hM_log:6*Nat.log 2 N*(Nat.log 2 (2*(Qc S/3))+1)≤ Qc S/3:=by
     have hleN1:Nat.log 2 N≤ Nat.log 2 (2*N):=Nat.log_mono_right (by omega)
     have hleN2:Nat.log 2 (2*(Qc S/3))≤ Nat.log 2 (2*N):=by
      have hpN:Qc S≤ N:=by
       obtain⟨P,hPS,-,hPc,-⟩:=Wo S (card_pos.mp (by omega))
       have:=Zm (hPS.trans hsubS);rw[Nat.card_Icc] at this;omega
      exact Nat.log_mono_right (by omega)
     have hsq:((Nat.log 2 (2*N)+1:ℕ):ℝ)^2≤4*(N:ℝ)^((1:ℝ)/10):=by
      have h1':=pow_le_pow_left₀ (by positivity) hNlog2_ub 2
      have hr:((N:ℝ)^((1:ℝ)/20))^2=(N:ℝ)^((1:ℝ)/10):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
      push_cast;nlinarith
     have h2:(p_min:ℝ)/3-1≤((p_min/3:ℕ):ℝ):=by
      have:=Nat.lt_mul_div_succ p_min (show 0<3 by omega)
      have hR':(p_min:ℝ)≤3*(((p_min/3:ℕ):ℝ)+1):=by exact_mod_cast le_of_lt this
      linarith
     have h3:6*((Nat.log 2 (2*N)+1:ℕ):ℝ)^2+1≤(p_min:ℝ)/3:=by
      have:(1:ℝ)≤(N:ℝ)^((1:ℝ)/10):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
      linarith
     have hnat_log:6*(Nat.log 2 (2*N)+1)^2≤ p_min/3:=by
      have hcast:((6*(Nat.log 2 (2*N)+1)^2:ℕ):ℝ)≤((p_min/3:ℕ):ℝ):=by push_cast at h3 ⊢;linarith
      exact_mod_cast hcast
     calc 6*Nat.log 2 N*(Nat.log 2 (2*(Qc S/3))+1)
         ≤ 6*(Nat.log 2 (2*N)+1)*(Nat.log 2 (2*N)+1) :=Nat.mul_le_mul (Yd 6 (by omega)) (by omega)
       _=6*(Nat.log 2 (2*N)+1)^2:=by ring
       _≤ p_min/3:=hnat_log
       _≤ Qc S/3:=Nat.div_le_div_right hp_ge_pmin
    have hrB:=X5 N S hsubS (by omega) hrough_p hM_log
    exact (Nat.mul_le_mul hkm (Nat.pow_le_pow_left hp_ge_pmin 2)).trans hrB
  have hN3:6*(Q_rB.card*(k*p_min^2))≤12000*(Nat.log 2 (2*N)+1)*N^3:=by
   calc 6*(Q_rB.card*(k*p_min^2))
       ≤ 6*(12000*(Nat.log 2 (2*N)+1)*N.choose 3):=Yd 6 hnat
     _=12000*(Nat.log 2 (2*N)+1)*(6*N.choose 3):=by ring
     _≤12000*(Nat.log 2 (2*N)+1)*N^3:=Yd _ (Wq N)
  have hR:6*(Q_rB.card:ℝ)*((k:ℝ)*(p_min:ℝ)^2) ≤12000*((Nat.log 2 (2*N):ℝ)+1)*(N:ℝ)^3:=by
   have h1:((6*(Q_rB.card*(k*p_min^2)):ℕ):ℝ) ≤((12000*(Nat.log 2 (2*N)+1)*N^3:ℕ):ℝ):=by exact_mod_cast hN3
   push_cast at h1;linarith
  have hkp2_lb:(N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)≤(k:ℝ)*(p_min:ℝ)^2:=by
   have hp2:(N:ℝ)^((3:ℝ)/5)/(10^30:ℝ)≤(p_min:ℝ)^2:=by
    have hsq:=pow_le_pow_left₀ (by positivity) hp_min_lb 2
    have hr:((N:ℝ)^((3:ℝ)/10))^2=(N:ℝ)^((3:ℝ)/5):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
    rw[div_pow,hr] at hsq
    have h10:((10^15:ℝ))^2=(10^30:ℝ):=by norm_num
    rw[h10] at hsq;exact hsq
   have hr11:(N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((3:ℝ)/5)=(N:ℝ)^((11:ℝ)/10):=by rw[←Real.rpow_add hN_pos];norm_num
   calc (N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)
       = ((N:ℝ)^((1:ℝ)/2)/20000)*((N:ℝ)^((3:ℝ)/5)/(10^30:ℝ)):=by rw[←hr11];ring
     _≤(k:ℝ)*(p_min:ℝ)^2:=mul_le_mul hk_lb hp2 (by positivity) (by positivity)
  have hrhs_le:12000*((Nat.log 2 (2*N):ℝ)+1)*(N:ℝ)^3 ≤24000*(N:ℝ)^((61:ℝ)/20):=by
   have hr61:(N:ℝ)^((1:ℝ)/20)*(N:ℝ)^3=(N:ℝ)^((61:ℝ)/20):=by rw[show (N:ℝ)^3=(N:ℝ)^(3:ℝ) from (Real.rpow_natCast _ 3).symm,←Real.rpow_add hN_pos];norm_num
   calc 12000*((Nat.log 2 (2*N):ℝ)+1)*(N:ℝ)^3
       ≤ 12000*(2*(N:ℝ)^((1:ℝ)/20))*(N:ℝ)^3:=by nlinarith[pow_nonneg hN_pos.le 3]
     _=24000*((N:ℝ)^((1:ℝ)/20)*(N:ℝ)^3):=by ring
     _=24000*(N:ℝ)^((61:ℝ)/20):=by rw[hr61]
  have hdom:24000*(N:ℝ)^((61:ℝ)/20) ≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)):=by
   have hr1:(N:ℝ)^((61:ℝ)/20)=(N:ℝ)^((195:ℝ)/100)*(N:ℝ)^((11:ℝ)/10):=by rw[←Real.rpow_add hN_pos];norm_num
   have hmul:=Zo h195 (show (0:ℝ)≤(N:ℝ)^((11:ℝ)/10) by positivity)
   rw[mul_assoc,←hr1] at hmul
   have hre:6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)) =(3/(2*10^36:ℝ))*((N:ℝ)^2*(N:ℝ)^((11:ℝ)/10)):=by ring
   have hc:(24000:ℝ)≤(3/(2*10^36:ℝ))*(10^42:ℝ):=by norm_num
   have hnn:(0:ℝ)≤(N:ℝ)^((61:ℝ)/20):=by positivity
   calc 24000*(N:ℝ)^((61:ℝ)/20)
       ≤ ((3/(2*10^36:ℝ))*(10^42:ℝ))*(N:ℝ)^((61:ℝ)/20):=Zo hc hnn
     _=(3/(2*10^36:ℝ))*((10^42:ℝ)*(N:ℝ)^((61:ℝ)/20)):=by ring
     _≤(3/(2*10^36:ℝ))*((N:ℝ)^2*(N:ℝ)^((11:ℝ)/10)):=Zp hmul (by positivity)
     _=6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)):=hre.symm
  have hstep:6*(Q_rB.card:ℝ)*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)) ≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)):=by
   have hle1:=Zp hkp2_lb (show (0:ℝ)≤6*(Q_rB.card:ℝ) by positivity)
   linarith only[hle1,hR,hrhs_le,hdom]
  exact le_of_mul_le_mul_right (by linarith only[hstep] :(Q_rB.card:ℝ)*(6*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ))) ≤((5/1000:ℝ)*(N:ℝ)^2)*(6*((N:ℝ)^((11:ℝ)/10)/(2*10^34:ℝ)))) (by positivity)

end Szabo272
