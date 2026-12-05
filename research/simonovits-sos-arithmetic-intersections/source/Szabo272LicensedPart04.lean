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
public import Szabo272LicensedPart03
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Ka (e:ℕ):e+1≤2^e:=by
 induction e with
 | zero=>norm_num
 | succ k ih =>
  have:1≤2^k:=Nat.one_le_two_pow
  rw[pow_succ];omega
lemma X4 (L:ℕ) (hL:1≤ L) :L.divisors.card^5≤512^11*L:=by
 have hL0:L≠0:=by omega
 have hcard:L.divisors.card=∏ p∈L.primeFactors,(L.factorization p+1):=by rw[Nat.card_divisors hL0]
 rw[hcard,←Finset.prod_pow]
 have hsmall_card:(L.primeFactors.filter (fun p=>p<32)).card≤11:=by
  have hsub:L.primeFactors.filter (fun p=>p<32) ⊆
    ({2,3,5,7,11,13,17,19,23,29,31}:Zf ℕ):=by
   intro p hp;obtain⟨hpf,hlt⟩:=Za.mp hp;have hpr:=Nat.prime_of_mem_primeFactors hpf
   interval_cases p <;> first|exact absurd hpr (by decide)|simp
  exact (Zm hsub).trans (by decide)
 have hLprod:L=∏ p∈L.primeFactors,p^L.factorization p :=Nat.prod_primeFactors_pow_factorization hL0
 have hsplit:∏ p∈L.primeFactors,(L.factorization p+1)^5 =(∏ p∈L.primeFactors.filter (fun p=>p<32),(L.factorization p+1)^5) *(∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),(L.factorization p+1)^5) :=(prod_filter_mul_prod_filter_not L.primeFactors (fun p=>p<32) _).symm
 have hsplitL:L =(∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p) *(∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),p^L.factorization p):=by
  conv_lhs=>rw[hLprod]
  exact (prod_filter_mul_prod_filter_not L.primeFactors (fun p=>p<32) _).symm
 have h1:∏ p∈L.primeFactors.filter (fun p=>p<32),(L.factorization p+1)^5 ≤512^11*∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p:=by
  calc ∏ p∈L.primeFactors.filter (fun p=>p<32),(L.factorization p+1)^5
      ≤ ∏ p∈L.primeFactors.filter (fun p=>p<32),(512*p^L.factorization p):=by
        refine prod_le_prod' fun p hp=>?_
        have hpr:=Nat.prime_of_mem_primeFactors (Za.mp hp).1
        exact (Xw _).trans
          (Yd 512 (Nat.pow_le_pow_left hpr.two_le _))
    _=512^(L.primeFactors.filter (fun p=>p<32)).card *
          ∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p:=by
        rw[Finset.prod_mul_distrib,Finset.prod_const]
    _≤512^11*∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p :=
        Yc _ (Nat.pow_le_pow_right (by omega) hsmall_card)
 have h2:∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),(L.factorization p+1)^5 ≤∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),p^L.factorization p:=by
  refine prod_le_prod' fun p hp=>?_
  have hp32:32≤ p:=by have:=(Za.mp hp).2;omega
  calc (L.factorization p+1)^5
      ≤ (2^L.factorization p)^5:=Nat.pow_le_pow_left (Ka _) 5
    _=(2^5)^L.factorization p:=by rw[←pow_mul,mul_comm,pow_mul]
    _=32^L.factorization p:=by norm_num
    _≤ p^L.factorization p:=Nat.pow_le_pow_left hp32 _
 calc ∏ p∈L.primeFactors,(L.factorization p+1)^5
     = (∏ p∈L.primeFactors.filter (fun p=>p<32),(L.factorization p+1)^5) *(∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),(L.factorization p+1)^5):=hsplit
   _≤(512^11*∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p) *
         ∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),p^L.factorization p :=
       Nat.mul_le_mul h1 h2
   _=512^11*((∏ p∈L.primeFactors.filter (fun p=>p<32),p^L.factorization p) *
         ∏ p∈L.primeFactors.filter (fun p=>¬ (p<32)),p^L.factorization p):=by ring
   _=512^11*L:=by rw[←hsplitL]
lemma Xj (L:ℕ) (hL:1≤ L) :(L.divisors.card:ℝ)≤(512^3:ℝ)*(L:ℝ)^((1:ℝ)/5):=by
 have h5:((L.divisors.card:ℝ))^(5:ℕ)≤((512^11:ℕ):ℝ)*(L:ℝ):=by exact_mod_cast X4 L hL
 have h5':((L.divisors.card:ℝ))^(5:ℕ)≤((512^3:ℝ)*(L:ℝ)^((1:ℝ)/5))^(5:ℕ):=by
  rw[mul_pow,←Real.rpow_natCast ((L:ℝ)^((1:ℝ)/5)) 5,←Real.rpow_mul (Nat.cast_nonneg L)];norm_num
  have h11:((512^11:ℕ):ℝ)≤(512:ℝ)^15:=by norm_num
  nlinarith[Nat.cast_nonneg (α:=ℝ) L]
 exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h5'
lemma X1 (L:ℕ) (hL:1≤ L) :L.primeFactors.card≤ Nat.log 2 L:=by
 have hpow:2^L.primeFactors.card≤ L:=by
  calc 2^L.primeFactors.card=∏ _p∈L.primeFactors,2:=by rw[Finset.prod_const]
    _≤∏ p∈L.primeFactors,p :=
      prod_le_prod' fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le
    _≤ L:=Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd L)
 exact Nat.le_log_of_pow_le (by omega) hpow
lemma Vr (k:ℕ) (hk:16≤ k):k^4≤2^k:=by
 induction k,hk using Nat.le_induction with
 | base=>norm_num
 | succ m hm ih =>
  have hstep:(m+1)^4≤2*m^4:=by nlinarith[sq_nonneg m,mul_self_nonneg (m^2)]
  rw[pow_succ' 2 m];exact hstep.trans (Yd 2 ih)
lemma Vq (M:ℕ) (hM:1000000≤ M) :M≤3*((Ioc M (2*M)).filter Nat.Prime).card*(Nat.log 2 (2*M)+1):=by
 have hM2:2< M:=by omega
 have hMpos:0< M:=by omega
 have h2Mpos:1≤2*M:=by omega
 let P:=(Ioc M (2*M)).filter Nat.Prime
 have hcb_le:M.centralBinom ≤(2*M)^Nat.sqrt (2*M)*4^(2*M/3)*(2*M)^P.card:=by
  let f:ℕ->ℕ:=fun p=>p^M.centralBinom.factorization p
  have hprod:=M.prod_pow_factorization_centralBinom
  let R:=range (2*M+1)
  let S1:=(range (2*M/3+1)).filter Nat.Prime
  have hzero:∀ p∈R,p∉S1->p∉P->f p=1:=by
   intro p hp hnot1 hnotP;have hp_le:p≤2*M:=Nat.lt_succ_iff.mp (mem_range.mp hp)
   by_cases hpr:p.Prime
   ·rcases le_or_gt p (2*M/3) with hle1|hgt1
    ·exact absurd (Za.mpr ⟨mem_range.mpr (by omega),hpr⟩) hnot1
    ·rcases le_or_gt p M with hle2|hgt2
     ·dsimp only[f]
      have h3:2*M<3*p:=by omega
      rw[Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hM2 hle2 h3,pow_zero]
     ·exact absurd (Za.mpr ⟨mem_Ioc.mpr ⟨hgt2,hp_le⟩,hpr⟩) hnotP
   ·dsimp only[f]
    rw[Nat.factorization_eq_zero_of_not_prime M.centralBinom hpr,pow_zero]
  have hdisj:Disjoint S1 P:=by rw[Zk];intro p hp1 hpP;have h1:=mem_range.mp (Za.mp hp1).1;have h2:=(mem_Ioc.mp (Za.mp hpP).1).1;omega
  have hsub:S1∪P⊆R:=by
   intro p hp
   rcases Zd.mp hp with hp1|hpP
   ·have:=mem_range.mp (Za.mp hp1).1
    exact mem_range.mpr (by omega)
   ·have:=(mem_Ioc.mp (Za.mp hpP).1).2
    exact mem_range.mpr (by omega)
  have hcb_eq:M.centralBinom=(∏ p∈S1,f p)*(∏ p∈P,f p):=by
   rw[←hprod,←Finset.prod_union hdisj]
   exact (prod_subset hsub (fun p hp hnot=>by
    rw[Zd,not_or] at hnot;exact hzero p hp hnot.1 hnot.2)).symm
  rw[hcb_eq]
  refine Nat.mul_le_mul ?_ ?_
  ·
   rw[←prod_filter_mul_prod_filter_not S1 (·≤ Nat.sqrt (2*M))]
   refine Nat.mul_le_mul ?_ ?_
   ·refine (prod_le_prod' fun p _ =>
      Nat.pow_factorization_choose_le (mul_pos two_pos hMpos)).trans ?_
    rw[Finset.prod_const]
    refine Nat.pow_le_pow_right h2Mpos ?_
    have hsub':S1.filter (·≤ Nat.sqrt (2*M))⊆Icc 1 (Nat.sqrt (2*M)):=by intro p hp;obtain⟨hp1,hple⟩:=Za.mp hp;exact Zb.mpr ⟨(Za.mp hp1).2.one_lt.le,hple⟩
    exact (Zm hsub').trans (by rw[Nat.card_Icc];omega)
   ·refine le_trans ?_ (primorial_le_four_pow (2*M/3))
    refine (prod_le_prod' fun p hp=>(?_:f p≤ p)).trans ?_
    ·obtain⟨h1,h2⟩:=Za.mp hp
     refine (Nat.pow_le_pow_right (Za.mp h1).2.one_lt.le ?_).trans (pow_one p).le
     exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
    ·refine prod_le_prod_of_subset_of_one_le' (Zl _ _)
      (fun p hp _=>(Za.mp hp).2.one_lt.le)
  ·
   refine (prod_le_prod' fun p _ =>
     Nat.pow_factorization_choose_le (mul_pos two_pos hMpos)).trans ?_
   rw[Finset.prod_const]
 have h4M:4^M< M*M.centralBinom:=Nat.four_pow_lt_mul_centralBinom M (by omega)
 have hcomb:4^M< M*(2*M)^Nat.sqrt (2*M)*4^(2*M/3)*(2*M)^P.card:=by
  calc 4^M< M*M.centralBinom:=h4M
    _≤ M*((2*M)^Nat.sqrt (2*M)*4^(2*M/3)*(2*M)^P.card) :=
      Yd M hcb_le
    _=M*(2*M)^Nat.sqrt (2*M)*4^(2*M/3)*(2*M)^P.card:=by ring
 set L:=Nat.log 2 (2*M)
 have hL16:16≤ L:=Nat.le_log_of_pow_le (by omega) (by omega)
 have h2M_lt:2*M<2^(L+1):=Nat.lt_pow_succ_log_self (by omega) (2*M)
 have hL4:L^4≤2*M:=(Vr L hL16).trans (Nat.pow_log_le_self 2 (by omega))
 have hsq_le:Nat.sqrt (2*M)*Nat.sqrt (2*M)≤2*M:=Nat.sqrt_le (2*M)
 have hprod_le:(Nat.sqrt (2*M)+1)*(L+1)≤ M/3:=by
  have hs1:Nat.sqrt (2*M)≥1000:=Nat.le_sqrt.mpr (by omega)
  have h1:(Nat.sqrt (2*M)+1)^2≤2*(2*M):=by nlinarith
  have h2:(L+1)^4≤2*L^4:=by nlinarith[sq_nonneg L,mul_self_nonneg (L^2)]
  have h3':((Nat.sqrt (2*M)+1)*(L+1))^4≤(M/3)^4:=by
   have h1sq:(Nat.sqrt (2*M)+1)^4≤(4*M)^2:=by
    calc (Nat.sqrt (2*M)+1)^4=((Nat.sqrt (2*M)+1)^2)^2:=by ring
      _≤(2*(2*M))^2:=Nat.pow_le_pow_left h1 2
      _=(4*M)^2:=by ring
   have h64:((Nat.sqrt (2*M)+1)*(L+1))^4≤64*M^3:=by
    calc ((Nat.sqrt (2*M)+1)*(L+1))^4
        = (Nat.sqrt (2*M)+1)^4*(L+1)^4:=by ring
      _≤(4*M)^2*(2*(2*M)):=Nat.mul_le_mul h1sq (h2.trans (Yd 2 hL4))
      _=64*M^3:=by ring
   have hM3:3*(M/3)+2≥M:=by omega
   have hM3_lo:M/3≥333333:=by omega
   have hM3_pow:64*M^3≤(M/3)^4:=by
    have hMle:M≤4*(M/3):=by omega
    have hM3_cube:M^3≤64*(M/3)^3:=by
     calc M^3≤(4*(M/3))^3:=Nat.pow_le_pow_left hMle 3
       _=64*(M/3)^3:=by ring
    calc 64*M^3≤64*(64*(M/3)^3):=Yd 64 hM3_cube
      _=4096*(M/3)^3:=by ring
      _≤(M/3)*(M/3)^3:=Yc _ (by omega)
      _=(M/3)^4:=by ring
   exact h64.trans hM3_pow
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) h3'
 have hleft:M*(2*M)^Nat.sqrt (2*M)≤2^(M/3):=by
  calc M*(2*M)^Nat.sqrt (2*M)
      ≤ (2*M)*(2*M)^Nat.sqrt (2*M):=Yc _ (by omega)
    _=(2*M)^(Nat.sqrt (2*M)+1):=by rw[pow_succ']
    _≤(2^(L+1))^(Nat.sqrt (2*M)+1):=Nat.pow_le_pow_left h2M_lt.le _
    _=2^((L+1)*(Nat.sqrt (2*M)+1)):=by rw[←pow_mul]
    _≤2^(M/3):=Nat.pow_le_pow_right (by omega) (by rw[mul_comm];exact hprod_le)
 have hPpow:(2*M)^P.card≤2^((L+1)*P.card):=by
  calc (2*M)^P.card≤(2^(L+1))^P.card:=Nat.pow_le_pow_left h2M_lt.le _
    _=2^((L+1)*P.card):=by rw[←pow_mul]
 have h4eq:∀ t,4^t=2^(2*t):=fun t=>by
  calc 4^t=(2^2)^t:=by norm_num
    _=2^(2*t):=by rw[←pow_mul]
 have hexp:2^(2*M)<2^(M/3+2*(2*M/3)+(L+1)*P.card):=by
  calc 2^(2*M)=4^M:=(h4eq M).symm
    _< M*(2*M)^Nat.sqrt (2*M)*4^(2*M/3)*(2*M)^P.card:=hcomb
    _≤2^(M/3)*2^(2*(2*M/3))*2^((L+1)*P.card):=by
      rw[h4eq (2*M/3)];exact Nat.mul_le_mul (Yc _ hleft) hPpow
    _=2^(M/3+2*(2*M/3)+(L+1)*P.card):=by rw[pow_add,pow_add]
 have hlt:2*M< M/3+2*(2*M/3)+(L+1)*P.card :=(Nat.pow_lt_pow_iff_right (by omega:1<2)).mp hexp
 have hdiv:M/3+2*(2*M/3)≤5*M/3:=by omega
 have h3P:M≤3*((L+1)*P.card):=by omega
 calc M≤3*((L+1)*P.card):=h3P
   _=3*P.card*(L+1):=by ring

end Szabo272
