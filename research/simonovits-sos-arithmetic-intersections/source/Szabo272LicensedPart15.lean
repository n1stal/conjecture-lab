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
public import Szabo272LicensedPart14

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Qw (N c:ℕ) (hN:1≤ N) (Sc:Zf (Zf ℕ)) (P:Zf ℕ)
  (hSc:Zt N Sc)
  (hnonAP:∀ S∈Sc,¬ IsAP S)
  (hc_all:∀ S∈Sc,c∈S)
  (hP_sub:P⊆(Icc 1 N).erase c)
  (hP_hit:∀ S∈Sc,(S∩P).Nonempty) :
  ((Sc \ Qa c P Sc).card:ℝ)≤8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 have hnat:=V9 N c Sc P hSc hnonAP hc_all hP_sub hP_hit
 have hcast:((Sc \ Qa c P Sc).card:ℝ) ≤8*∑ L∈Icc 1 N,((L.divisors.card:ℝ)^2):=by exact_mod_cast hnat
 have hterm:∀ L∈Icc 1 N,(L.divisors.card:ℝ)^2≤(512:ℝ)^6*(N:ℝ)^((2:ℝ)/5):=by
  intro L hL;have hL1:=(Zb.mp hL).1;have hLN:=(Zb.mp hL).2;have h1:(L.divisors.card:ℝ)≤(512:ℝ)^3*(L:ℝ)^((1:ℝ)/5):=Xj L hL1
  have h2:(L:ℝ)^((1:ℝ)/5)≤(N:ℝ)^((1:ℝ)/5) :=Real.rpow_le_rpow (Nat.cast_nonneg L) (by exact_mod_cast hLN) (by norm_num)
  have h3:(L.divisors.card:ℝ)≤(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5):=by
   have:(0:ℝ)≤(512:ℝ)^3:=by positivity
   nlinarith
  have hsq:=pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  have hrpow2:((N:ℝ)^((1:ℝ)/5))^2=(N:ℝ)^((2:ℝ)/5):=by rw[←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg N)];norm_num
  calc (L.divisors.card:ℝ)^2≤((512:ℝ)^3*(N:ℝ)^((1:ℝ)/5))^2:=hsq
    _=(512:ℝ)^6*((N:ℝ)^((1:ℝ)/5))^2:=by ring
    _=(512:ℝ)^6*(N:ℝ)^((2:ℝ)/5):=by rw[hrpow2]
 have hsum:∑ L∈Icc 1 N,(L.divisors.card:ℝ)^2 ≤(N:ℝ)*((512:ℝ)^6*(N:ℝ)^((2:ℝ)/5)):=by
  calc ∑ L∈Icc 1 N,(L.divisors.card:ℝ)^2
      ≤ ∑ _L∈Icc 1 N,((512:ℝ)^6*(N:ℝ)^((2:ℝ)/5)):=Finset.sum_le_sum hterm
    _=(N:ℝ)*((512:ℝ)^6*(N:ℝ)^((2:ℝ)/5)):=by
        rw[Finset.sum_const,Nat.card_Icc,nsmul_eq_mul];simp
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hrpow75:(N:ℝ)*(N:ℝ)^((2:ℝ)/5)=(N:ℝ)^((7:ℝ)/5):=by
  calc (N:ℝ)*(N:ℝ)^((2:ℝ)/5)
      = (N:ℝ)^(1:ℝ)*(N:ℝ)^((2:ℝ)/5):=by rw[Real.rpow_one]
    _=(N:ℝ)^((1:ℝ)+2/5):=(Real.rpow_add hNpos _ _).symm
    _=(N:ℝ)^((7:ℝ)/5):=by norm_num
 calc ((Sc \ Qa c P Sc).card:ℝ)
     ≤ 8*∑ L∈Icc 1 N,(L.divisors.card:ℝ)^2:=hcast
   _≤8*((N:ℝ)*((512:ℝ)^6*(N:ℝ)^((2:ℝ)/5))):=by linarith
   _=8*(512:ℝ)^6*((N:ℝ)*(N:ℝ)^((2:ℝ)/5)):=by ring
   _=8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by rw[hrpow75]
lemma Q6 (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (Sc:Zf (Zf ℕ)) (P:Zf ℕ)
  (hSc:Zt N Sc)
  (hnonAP:∀ S∈Sc,¬ IsAP S)
  (hc_all:∀ S∈Sc,c∈S)
  (hP_sub:P⊆(Icc 1 N).erase c)
  (hP_hit:∀ S∈Sc,(S∩P).Nonempty) :
  (Sc.card:ℝ)≤(P.card:ℝ)*(N:ℝ)-(P.card:ℝ)^2/2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 have hpart:Sc.card=(Qa c P Sc).card+(Sc \ Qa c P Sc).card:=by
  have:=Yb (Qx c P Sc);omega
 have hhit:(Qa c P Sc).card≤(Qj N c P).card:=by
  have h:=Qq (P:=P) hSc hc_all (Forbid:=∅) (Finset.empty_subset _)
   (fun _ _=>Finset.disjoint_empty_right _)
  simpa using h
 have hhitR:((Qa c P Sc).card:ℝ)≤(P.card:ℝ)*(N:ℝ)-(P.card:ℝ)^2/2 :=le_trans (by exact_mod_cast hhit) (Wc N c hc P hP_sub)
 have herr:=Qw N c hN Sc P hSc hnonAP hc_all hP_sub hP_hit
 have hpartR:(Sc.card:ℝ)=((Qa c P Sc).card:ℝ)+((Sc \ Qa c P Sc).card:ℝ):=by exact_mod_cast hpart
 linarith
lemma Qi {a b C:ℝ} (hab:a< b) :∀ᶠ N:ℕ in Filter.atTop,C*(N:ℝ)^a≤(N:ℝ)^b:=by
 have hdiff:0< b-a:=by linarith
 have htend:Filter.Tendsto (fun N:ℕ=>(N:ℝ)^(b-a)) Filter.atTop Filter.atTop :=(tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
 filter_upwards [htend.eventually (Filter.eventually_ge_atTop (max C 1)),Filter.eventually_ge_atTop 1] with N hN hN1
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN1
 have hNa_pos:(0:ℝ)≤(N:ℝ)^a:=by positivity
 have hC:C≤(N:ℝ)^(b-a):=(Ym C 1).trans hN
 calc C*(N:ℝ)^a≤(N:ℝ)^(b-a)*(N:ℝ)^a:=Zo hC hNa_pos
   _=(N:ℝ)^((b-a)+a):=(Real.rpow_add hNpos _ _).symm
   _=(N:ℝ)^b:=by ring_nf
lemma Wr {ε:ℝ} (hε:0<ε) :∀ᶠ N:ℕ in Filter.atTop,log (N:ℝ)+2≤(N:ℝ)^ε:=by
 filter_upwards [Qi (a:=ε/2) (b:=ε) (C:=2/ε+2) (by linarith),Filter.eventually_ge_atTop 1] with N hdom hN1
 have hN1R:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN1
 have hNpos:(0:ℝ)<(N:ℝ):=by linarith
 have h1:log ((N:ℝ)^(ε/2))≤(N:ℝ)^(ε/2)-1 :=Real.log_le_sub_one_of_pos (by positivity)
 rw[Real.log_rpow hNpos] at h1
 have hlog:log (N:ℝ)≤(2/ε)*(N:ℝ)^(ε/2):=by
  have hmul:=Zp h1 (show (0:ℝ)≤2/ε by positivity)
  have hEq:(2/ε)*(ε/2*log (N:ℝ))=log (N:ℝ):=by field_simp
  have hpos2:(0:ℝ)≤2/ε:=by positivity
  linarith
 have hpow1:(1:ℝ)≤(N:ℝ)^(ε/2):=Real.one_le_rpow hN1R (by linarith)
 linarith
lemma Xk (N k s₂ q₀:ℕ)
  (hN_big:10^12≤ N)
  (h310:(10^22:ℝ)*(N:ℝ)^((1:ℝ)/10)≤(N:ℝ)^((3:ℝ)/10))
  (hlog100:log (N:ℝ)+2≤(N:ℝ)^((1:ℝ)/100))
  (hs₂_ub:(s₂:ℝ)≤60*(N:ℝ)^((1:ℝ)/2))
  (hk_lb:(N:ℝ)^((1:ℝ)/2)/20000≤(k:ℝ))
  (hk_big:5100≤ k)
  (hq₀_pos:1≤ q₀)
  (hq₀_lb:(N:ℝ)^((1:ℝ)/4)/2≤(q₀:ℝ))
  (hq₀_ub:(q₀:ℝ)≤(N:ℝ)^((1:ℝ)/4))
  (hk_4q₀:4*q₀+4≤ k)
  (Q'':Zf (Zf ℕ))
  (hQ''_sub:Zt N Q'')
  (hQ''_spec:∀ S∈Q'',¬ IsAP S/\k≤ S.card/\S.card< s₂) :
  ((Q''.filter (fun S=>S.card-Qc S≤ q₀)).card:ℝ)≤(5/1000:ℝ)*(N:ℝ)^2 ∧
  ((Q''.filter (fun S=>q₀< S.card-Qc S/\100*(S.card-Qc S)< S.card)).card:ℝ) ≤(5/1000:ℝ)*(N:ℝ)^2:=by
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
 set Q_near:=Q''.filter (fun S=>S.card-Qc S≤ q₀)
 set Q_mid:=Q''.filter (fun S=>q₀< S.card-Qc S/\100*(S.card-Qc S)< S.card)
 constructor
 ·have h1:=Kd N k s₂ q₀ hN1 hq₀_pos hk_4q₀ Q_near
   (hsub_ai Q_near (Zl _ _))
   (fun S hS=>by
    have hs:=hQ''_spec S (Za.mp hS).1;exact⟨hs.2.1,le_of_lt hs.2.2⟩)
   (fun S hS=>by
    have hs:=hQ''_spec S (Za.mp hS).1
    have hlt:=W8 (card_pos.mp (by omega)) hs.1
    exact⟨by omega,(Za.mp hS).2⟩)
  have hk_posR:(0:ℝ)<(k:ℝ):=by exact_mod_cast (by omega:0< k)
  have ht1:8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)/(k:ℝ)≤(2/1000:ℝ)*(N:ℝ)^2:=by
   rw[div_le_iff₀ hk_posR]
   have hq1:(q₀:ℝ)+1≤2*(N:ℝ)^((1:ℝ)/4):=by
    have:(1:ℝ)≤(N:ℝ)^((1:ℝ)/4):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    linarith
   have hlog:log (N:ℝ)+1≤(N:ℝ)^((1:ℝ)/100):=by linarith
   have hprod:8*((q₀:ℝ)+1)*(log (N:ℝ)+1)≤16*(N:ℝ)^((26:ℝ)/100):=by
    have hr:(N:ℝ)^((1:ℝ)/4)*(N:ℝ)^((1:ℝ)/100)=(N:ℝ)^((26:ℝ)/100):=by rw[←Real.rpow_add hN_pos];norm_num
    have hnn:0≤ log (N:ℝ)+1:=by
     have:=Real.log_nonneg (show (1:ℝ)≤(N:ℝ) by exact_mod_cast hN1);linarith
    calc 8*((q₀:ℝ)+1)*(log (N:ℝ)+1)
        ≤ 8*(2*(N:ℝ)^((1:ℝ)/4))*(N:ℝ)^((1:ℝ)/100):=by nlinarith
      _=16*((N:ℝ)^((1:ℝ)/4)*(N:ℝ)^((1:ℝ)/100)):=by ring
      _=16*(N:ℝ)^((26:ℝ)/100):=by rw[hr]
   have hdom:16*(N:ℝ)^((26:ℝ)/100)≤(2/1000:ℝ)*((N:ℝ)^((1:ℝ)/2)/20000):=by
    have hN24:(10^22:ℝ)≤(N:ℝ)^((24:ℝ)/100) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
    have hr2:(N:ℝ)^((26:ℝ)/100)*(N:ℝ)^((24:ℝ)/100)=(N:ℝ)^((1:ℝ)/2):=by rw[←Real.rpow_add hN_pos];norm_num
    have hle:(10^22:ℝ)*(N:ℝ)^((26:ℝ)/100)≤(N:ℝ)^((1:ℝ)/2):=by
     calc (10^22:ℝ)*(N:ℝ)^((26:ℝ)/100)
         ≤ (N:ℝ)^((24:ℝ)/100)*(N:ℝ)^((26:ℝ)/100) :=Zo hN24 (by positivity)
       _=(N:ℝ)^((1:ℝ)/2):=by rw[mul_comm,hr2]
    linarith
   have hle2:8*((q₀:ℝ)+1)*(log (N:ℝ)+1)≤(2/1000:ℝ)*(k:ℝ):=by linarith
   calc 8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)
       = (8*((q₀:ℝ)+1)*(log (N:ℝ)+1))*(N:ℝ)^2:=by ring
     _≤((2/1000:ℝ)*(k:ℝ))*(N:ℝ)^2:=Zo hle2 (by positivity)
     _=(2/1000:ℝ)*(N:ℝ)^2*(k:ℝ):=by ring
  have ht2:16*((q₀:ℝ)+1+(s₂:ℝ))*(N:ℝ)^2/(k:ℝ)^2≤(2/1000:ℝ)*(N:ℝ)^2:=by
   rw[div_le_iff₀ (by positivity:(0:ℝ)<(k:ℝ)^2)]
   have hq1s:(q₀:ℝ)+1+(s₂:ℝ)≤62*(N:ℝ)^((1:ℝ)/2):=by
    have h1':(N:ℝ)^((1:ℝ)/4)≤(N:ℝ)^((1:ℝ)/2) :=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    have h2':(1:ℝ)≤(N:ℝ)^((1:ℝ)/2):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    linarith
   have hk_sq:(N:ℝ)/(4*10^8:ℝ)≤(k:ℝ)^2:=by
    have hsq:=pow_le_pow_left₀ (by positivity) hk_lb 2
    have hr:((N:ℝ)^((1:ℝ)/2))^2=(N:ℝ):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
    nlinarith
   have hdom:16*(62*(N:ℝ)^((1:ℝ)/2))≤(2/1000:ℝ)*((N:ℝ)/(4*10^8:ℝ)):=by
    have hN12:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/2) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
    have hr2:(N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((1:ℝ)/2)=(N:ℝ):=by rw[←Real.rpow_add hN_pos];norm_num
    nlinarith
   have hle2:16*((q₀:ℝ)+1+(s₂:ℝ))≤(2/1000:ℝ)*(k:ℝ)^2:=by linarith
   calc 16*((q₀:ℝ)+1+(s₂:ℝ))*(N:ℝ)^2
       ≤ ((2/1000:ℝ)*(k:ℝ)^2)*(N:ℝ)^2:=Zo hle2 (by positivity)
     _=(2/1000:ℝ)*(N:ℝ)^2*(k:ℝ)^2:=by ring
  linarith
 ·have hnat:=Qr N (q₀*k^2) 100 Q_mid
   (hsub_ai Q_mid (Zl _ _)) fun S hS=>by
    obtain⟨hSQ'',hqgt,hqlt⟩:=Za.mp hS;have hkm:k≤ S.card:=(hQ''_spec S hSQ'').2.1
    have hc2:=Xu S (by omega) (by omega) hqlt
    exact (Nat.mul_le_mul (le_of_lt hqgt) (Nat.pow_le_pow_left hkm 2)).trans hc2
  have hN3:6*(Q_mid.card*(q₀*k^2))≤100*N^3:=by
   calc 6*(Q_mid.card*(q₀*k^2))≤6*(100*N.choose 3):=Yd 6 hnat
     _=100*(6*N.choose 3):=by ring
     _≤100*N^3:=Yd 100 (Wq N)
  have hR:6*(Q_mid.card:ℝ)*((q₀:ℝ)*(k:ℝ)^2)≤100*(N:ℝ)^3:=by
   have:((6*(Q_mid.card*(q₀*k^2)):ℕ):ℝ)≤((100*N^3:ℕ):ℝ):=by exact_mod_cast hN3
   push_cast at this;linarith
  have hqk_lb:(N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)≤(q₀:ℝ)*(k:ℝ)^2:=by
   have hk_sq:(N:ℝ)/(4*10^8:ℝ)≤(k:ℝ)^2:=by
    have hsq:=pow_le_pow_left₀ (by positivity) hk_lb 2
    have hr:((N:ℝ)^((1:ℝ)/2))^2=(N:ℝ):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
    nlinarith
   have hr54:(N:ℝ)^((1:ℝ)/4)*(N:ℝ)=(N:ℝ)^((5:ℝ)/4):=by
    calc (N:ℝ)^((1:ℝ)/4)*(N:ℝ)
        = (N:ℝ)^((1:ℝ)/4)*(N:ℝ)^(1:ℝ):=by rw[Real.rpow_one]
      _=(N:ℝ)^((1:ℝ)/4+1):=(Real.rpow_add hN_pos _ _).symm
      _=(N:ℝ)^((5:ℝ)/4):=by norm_num
   calc (N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)
       = ((N:ℝ)^((1:ℝ)/4)/2)*((N:ℝ)/(4*10^8:ℝ)):=by rw[←hr54];ring
     _≤(q₀:ℝ)*(k:ℝ)^2:=mul_le_mul hq₀_lb hk_sq (by positivity) (by positivity)
  have hdom:100*(N:ℝ)^3≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)):=by
   have hN14:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/4) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
   have hr134:(N:ℝ)^2*(N:ℝ)^((5:ℝ)/4)=(N:ℝ)^3*(N:ℝ)^((1:ℝ)/4):=by have h1':(N:ℝ)^2=(N:ℝ)^(2:ℝ):=(Real.rpow_natCast _ 2).symm;have h3':(N:ℝ)^3=(N:ℝ)^(3:ℝ):=(Real.rpow_natCast _ 3).symm;rw[h1',h3',←Real.rpow_add hN_pos,←Real.rpow_add hN_pos];norm_num
   have hle:(10^22:ℝ)*(N:ℝ)^3≤(N:ℝ)^2*(N:ℝ)^((5:ℝ)/4):=by
    rw[hr134,mul_comm];exact Zp hN14 (by positivity)
   have hre:6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)) =(3/(8*10^10:ℝ))*((N:ℝ)^2*(N:ℝ)^((5:ℝ)/4)):=by ring
   have hc:(100:ℝ)≤(3/(8*10^10:ℝ))*(10^22:ℝ):=by norm_num
   have hN3nn:(0:ℝ)≤(N:ℝ)^3:=pow_nonneg hN_pos.le 3
   calc 100*(N:ℝ)^3
       ≤ ((3/(8*10^10:ℝ))*(10^22:ℝ))*(N:ℝ)^3:=Zo hc hN3nn
     _=(3/(8*10^10:ℝ))*((10^22:ℝ)*(N:ℝ)^3):=by ring
     _≤(3/(8*10^10:ℝ))*((N:ℝ)^2*(N:ℝ)^((5:ℝ)/4)):=Zp hle (by positivity)
     _=6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)):=hre.symm
  have hstep:6*(Q_mid.card:ℝ)*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)) ≤6*((5/1000:ℝ)*(N:ℝ)^2)*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)):=by
   have hle1:=Zp hqk_lb (show (0:ℝ)≤6*(Q_mid.card:ℝ) by positivity)
   linarith
  exact le_of_mul_le_mul_right (by linarith:(Q_mid.card:ℝ)*(6*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ))) ≤((5/1000:ℝ)*(N:ℝ)^2)*(6*((N:ℝ)^((5:ℝ)/4)/(8*10^8:ℝ)))) (by positivity)

end Szabo272
