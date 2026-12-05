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
public import Szabo272LicensedPart16

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vh (N s₂:ℕ) (hN:1≤ N)
  (h1910a:10000*8*(512:ℝ)^6*(N:ℝ)^((19:ℝ)/10)≤(N:ℝ)^2)
  (hs₂_ub:(s₂:ℝ)≤60*(N:ℝ)^((1:ℝ)/2))
  (Q'':Zf (Zf ℕ)) (S₀:Zf ℕ)
  (hQ''_sub:Zt N Q'')
  (hQ''_nonAP:∀ S∈Q'',¬ IsAP S/\S.card< s₂)
  (hstar:∀ c∈Icc 1 N,∃ S∈Q'',c∉S)
  (hS₀:S₀∈Q'') (hS₀_ne:S₀.Nonempty)
  (hk_small:10000*S₀.card≤ Nat.sqrt N) :
  (Q''.card:ℝ)≤(29/1000:ℝ)*(N:ℝ)^2:=by
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 set k:=S₀.card
 have hcov:Q''⊆S₀.biUnion (fun c=>Q''.filter (fun S=>c∈S)):=by
  intro S hS
  by_cases heq:S=S₀
  ·subst heq
   obtain⟨c,hc⟩:=hS₀_ne;exact mem_biUnion.mpr ⟨c,hc,Za.mpr ⟨hS,hc⟩⟩
  ·obtain⟨l,hl,hl'⟩:=hQ''_sub.2 (Zc.mpr hS) (Zc.mpr hS₀) heq
   obtain⟨c,_,_,hk',-,hX⟩:=Qn (S∩S₀) l hl hl'
   have hc:=Zn.mp ((hX c).mpr ⟨0,hk',by simp⟩)
   exact mem_biUnion.mpr ⟨c,hc.2,Za.mpr ⟨hS,hc.1⟩⟩
 have hper_c:∀ c∈S₀,((Q''.filter (fun S=>c∈S)).card:ℝ) ≤60*(N:ℝ)^((3:ℝ)/2)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  intro c hcS₀;have hcI:c∈Icc 1 N:=Zy.mp (hQ''_sub.1 hS₀) hcS₀;obtain⟨Tc,hTc,hcnotTc⟩:=hstar c hcI
  have hTsub:Tc⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>hcnotTc (h ▸ hx),Zy.mp (hQ''_sub.1 hTc) hx⟩
  have hQc_sub:Zt N (Q''.filter (fun S=>c∈S)) :=⟨(Zl _ _).trans hQ''_sub.1,fun S hS T hT hST =>
    hQ''_sub.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
     (Zc.mpr (Zl _ _ (Zc.mp hT))) hST⟩
  have hThit:∀ S∈Q''.filter (fun S=>c∈S),(S∩Tc).Nonempty:=by
   intro S hS;obtain⟨hSQ'',hcS⟩:=Za.mp hS
   have hne:S≠Tc:=fun h=>hcnotTc (h ▸ hcS)
   obtain⟨l,hl,hl'⟩:=hQ''_sub.2 (Zc.mpr hSQ'') (Zc.mpr hTc) hne;obtain⟨a,_,_,hk',-,hX⟩:=Qn (S∩Tc) l hl hl'
   exact⟨a,(hX a).mpr ⟨0,hk',by simp⟩⟩
  have hbd:=Q6 N c hN hcI (Q''.filter (fun S=>c∈S)) Tc
   hQc_sub (fun S hS=>(hQ''_nonAP S (Za.mp hS).1).1)
   (fun S hS=>(Za.mp hS).2) hTsub hThit
  have hTlt:(Tc.card:ℝ)≤(s₂:ℝ):=by exact_mod_cast le_of_lt (hQ''_nonAP Tc hTc).2
  have hTN:(Tc.card:ℝ)*(N:ℝ)≤60*(N:ℝ)^((3:ℝ)/2):=by
   have hr:(N:ℝ)^((1:ℝ)/2)*(N:ℝ)=(N:ℝ)^((3:ℝ)/2):=by
    calc (N:ℝ)^((1:ℝ)/2)*(N:ℝ)
        = (N:ℝ)^((1:ℝ)/2)*(N:ℝ)^(1:ℝ):=by rw[Real.rpow_one]
      _=(N:ℝ)^((1:ℝ)/2+1):=(Real.rpow_add hN_pos _ _).symm
      _=(N:ℝ)^((3:ℝ)/2):=by norm_num
   nlinarith
  nlinarith[sq_nonneg (Tc.card:ℝ)]
 have hsum:(Q''.card:ℝ) ≤(k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)):=by
  calc (Q''.card:ℝ)
      ≤ ∑ c∈S₀,((Q''.filter (fun S=>c∈S)).card:ℝ):=by exact_mod_cast (Zm hcov).trans card_biUnion_le
    _≤∑ _c∈S₀,(60*(N:ℝ)^((3:ℝ)/2)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)) :=
        Finset.sum_le_sum hper_c
    _=(k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)):=by
        rw[Finset.sum_const,nsmul_eq_mul]
 have hkR:(k:ℝ)≤(N:ℝ)^((1:ℝ)/2)/10000:=by
  have h1:10000*(k:ℝ)≤(Nat.sqrt N:ℝ):=by exact_mod_cast hk_small
  have h2:(Nat.sqrt N:ℝ)≤(N:ℝ)^((1:ℝ)/2):=by
   rw[←Real.sqrt_eq_rpow (N:ℝ),Real.le_sqrt (by positivity) hN_pos.le]
   exact_mod_cast (by simpa [sq] using Nat.sqrt_le N:(Nat.sqrt N)^2≤ N)
  linarith
 have hr2:(N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((3:ℝ)/2)=(N:ℝ)^2:=by rw[←Real.rpow_add hN_pos];norm_num
 have hr19:(N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((7:ℝ)/5)=(N:ℝ)^((19:ℝ)/10):=by rw[←Real.rpow_add hN_pos];norm_num
 have hterm1:(k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2))≤(6/1000:ℝ)*(N:ℝ)^2:=by
  calc (k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2))
      ≤ ((N:ℝ)^((1:ℝ)/2)/10000)*(60*(N:ℝ)^((3:ℝ)/2)) :=Zo hkR (by positivity)
    _=(6/1000:ℝ)*((N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((3:ℝ)/2)):=by ring
    _=(6/1000:ℝ)*(N:ℝ)^2:=by rw[hr2]
 have hterm2:(k:ℝ)*(8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5))≤(1/1000:ℝ)*(N:ℝ)^2:=by
  have h19:10000*(8*(512:ℝ)^6*(N:ℝ)^((19:ℝ)/10))≤(N:ℝ)^2:=by
   have heq:10000*(8*(512:ℝ)^6*(N:ℝ)^((19:ℝ)/10)) =10000*8*(512:ℝ)^6*(N:ℝ)^((19:ℝ)/10):=by ring
   linarith only[h1910a,heq]
  calc (k:ℝ)*(8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5))
      ≤ ((N:ℝ)^((1:ℝ)/2)/10000)*(8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)) :=Zo hkR (by positivity)
    _≤8*(512:ℝ)^6*((N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((7:ℝ)/5)):=by
        have:(0:ℝ)≤8*(512:ℝ)^6*((N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((7:ℝ)/5)):=by positivity
        linarith
    _=8*(512:ℝ)^6*(N:ℝ)^((19:ℝ)/10):=by rw[hr19]
    _≤(1/1000:ℝ)*(N:ℝ)^2:=by linarith only[h19,sq_nonneg (N:ℝ)]
 have hdist:(k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)) =(k:ℝ)*(60*(N:ℝ)^((3:ℝ)/2))+(k:ℝ)*(8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)):=by ring
 linarith only[hsum,hdist,hterm1,hterm2,sq_nonneg (N:ℝ)]
lemma X3 :∀ᶠ N:ℕ in Filter.atTop,∀ (Q_small:Zf (Zf ℕ)),Zt N Q_small →
   (∀ S∈Q_small,¬ IsAP S/\S.card< Nat.ceil ((N:ℝ)^((2:ℝ)/3))) →
   (∀ c∈Icc 1 N,∃ S∈Q_small,c∉S) →
   (Q_small.card:ℝ)≤(5/100:ℝ)*(N:ℝ)^2:=by
 filter_upwards [Filter.eventually_ge_atTop (10^12:ℕ),Qi (a:=(5:ℝ)/3) (b:=2) (C:=10000) (by norm_num),Qi (a:=(7:ℝ)/5) (b:=2) (C:=10000*8*(512:ℝ)^6) (by norm_num),Qi (a:=(19:ℝ)/10) (b:=2) (C:=10000*8*(512:ℝ)^6) (by norm_num),Qi (a:=(1:ℝ)/10) (b:=(3:ℝ)/10) (C:=10^22) (by norm_num),Qi (a:=(195:ℝ)/100) (b:=2) (C:=10^42) (by norm_num),Wr (ε:=(1:ℝ)/100) (by norm_num),Wr (ε:=(1:ℝ)/20) (by norm_num)
 ] with N hN_big h53 h75 h1910a h310 h195 hlog100 hlog20
 intro Q_small hQ hQspec hempty;rw[Real.rpow_two] at h53 h75 h1910a h195
 have hN1:1≤ N:=by omega
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hN_bigR:((10^12:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast hN_big
 set s₂:=60*Nat.sqrt N
 have hsqrtN_ge:10^6≤ Nat.sqrt N:=by rw[Nat.le_sqrt];norm_num;omega
 have hs₂_big:5100≤ s₂:=by omega
 have hs₂_lb:(59:ℝ)*(N:ℝ)^((1:ℝ)/2)≤(s₂:ℝ):=by
  have h1:N<(Nat.sqrt N+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt N
  have h1R:(N:ℝ)≤((Nat.sqrt N:ℝ)+1)^2:=by exact_mod_cast le_of_lt h1
  have hsq:Real.sqrt (N:ℝ)≤(Nat.sqrt N:ℝ)+1:=by
   rw[Real.sqrt_le_left (by positivity)];exact h1R
  have hsq_eq:(N:ℝ)^((1:ℝ)/2)=Real.sqrt (N:ℝ):=(Real.sqrt_eq_rpow (N:ℝ)).symm
  have hsqrtR:(10^6:ℝ)≤(Nat.sqrt N:ℝ):=by exact_mod_cast hsqrtN_ge
  rw[hsq_eq];push_cast [s₂];nlinarith
 have hs₂_ub:(s₂:ℝ)≤60*(N:ℝ)^((1:ℝ)/2):=by
  have h1:(Nat.sqrt N)^2≤ N:=by simpa [sq] using Nat.sqrt_le N
  have h1R:((Nat.sqrt N:ℝ))^2≤(N:ℝ):=by exact_mod_cast h1
  have hsq:(Nat.sqrt N:ℝ)≤ Real.sqrt (N:ℝ):=by
   rw[Real.le_sqrt (by positivity) hN_pos.le];exact h1R
  rw[←Real.sqrt_eq_rpow (N:ℝ)];push_cast [s₂];linarith
 set Q_hi:=Q_small.filter (fun S=>s₂≤ S.card)
 set Q'':=Q_small.filter (fun S=>¬ (s₂≤ S.card))
 have hQsplit:Q_small.card=Q_hi.card+Q''.card :=(card_filter_add_card_filter_not (s:=Q_small) (p:=fun S=>s₂≤ S.card)).symm
 have hQhi_sub:Zt N Q_hi :=⟨(Zl _ _).trans hQ.1,fun S hS T hT hST =>
   hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
    (Zc.mpr (Zl _ _ (Zc.mp hT))) hST⟩
 have hQ''_sub:Zt N Q'' :=⟨(Zl _ _).trans hQ.1,fun S hS T hT hST =>
   hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
    (Zc.mpr (Zl _ _ (Zc.mp hT))) hST⟩
 have hQhi_bd:(Q_hi.card:ℝ)≤(21/1000:ℝ)*(N:ℝ)^2:=by
  have h1:=Xs N s₂ hs₂_big Q_hi hQhi_sub
   (fun S hS=>(hQspec S (Za.mp hS).1).1)
   (fun S hS=>(Za.mp hS).2)
  have hs₂_sq:3481*(N:ℝ)≤(s₂:ℝ)^2:=by
   have hsq:=pow_le_pow_left₀ (by positivity) hs₂_lb 2
   have hr:((N:ℝ)^((1:ℝ)/2))^2=(N:ℝ):=by rw[←Real.rpow_natCast,←Real.rpow_mul hN_pos.le];norm_num
   nlinarith
  have hdiv:70*(N:ℝ)^3/(s₂:ℝ)^2≤(21/1000:ℝ)*(N:ℝ)^2:=by
   rw[div_le_iff₀ (by positivity:(0:ℝ)<(s₂:ℝ)^2)]
   nlinarith
  exact h1.trans hdiv
 suffices hQ''_bd:(Q''.card:ℝ)≤(29/1000:ℝ)*(N:ℝ)^2 by
  have hspR:(Q_small.card:ℝ)=(Q_hi.card:ℝ)+(Q''.card:ℝ):=by exact_mod_cast hQsplit
  linarith
 by_cases hstar:∃ c∈Icc 1 N,∀ S∈Q'',c∈S
 ·obtain⟨c,hcI,hc_all⟩:=hstar
  obtain⟨T,hTQ,hcnotT⟩:=hempty c hcI
  have hTsub:T⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>hcnotT (h ▸ hx),Zy.mp (hQ.1 hTQ) hx⟩
  have hThit:∀ S∈Q'',(S∩T).Nonempty:=by
   intro S hS;have hSQ:=(Za.mp hS).1
   have hne:S≠T:=fun h=>hcnotT (h ▸ hc_all S hS)
   obtain⟨l,hl,hl'⟩:=hQ.2 (Zc.mpr hSQ) (Zc.mpr hTQ) hne;obtain⟨a,_,_,hk,-,hX⟩:=Qn (S∩T) l hl hl'
   exact⟨a,(hX a).mpr ⟨0,hk,by simp⟩⟩
  have hbd:=Q6 N c hN1 hcI Q'' T hQ''_sub
   (fun S hS=>(hQspec S (Za.mp hS).1).1) hc_all hTsub hThit
  have hTcard:(T.card:ℝ)≤(N:ℝ)^((2:ℝ)/3)+1:=by
   have hlt:T.card< Nat.ceil ((N:ℝ)^((2:ℝ)/3)):=(hQspec T hTQ).2
   have hle:(T.card:ℝ)≤(Nat.ceil ((N:ℝ)^((2:ℝ)/3)):ℝ):=by exact_mod_cast le_of_lt hlt
   have hcl:=Nat.ceil_lt_add_one (show (0:ℝ)≤(N:ℝ)^((2:ℝ)/3) by positivity)
   linarith
  have hTN:(T.card:ℝ)*(N:ℝ)≤(N:ℝ)^((5:ℝ)/3)+(N:ℝ):=by
   have hr:(N:ℝ)^((2:ℝ)/3)*(N:ℝ)=(N:ℝ)^((5:ℝ)/3):=by
    calc (N:ℝ)^((2:ℝ)/3)*(N:ℝ)
        = (N:ℝ)^((2:ℝ)/3)*(N:ℝ)^(1:ℝ):=by rw[Real.rpow_one]
      _=(N:ℝ)^((2:ℝ)/3+1):=(Real.rpow_add hN_pos _ _).symm
      _=(N:ℝ)^((5:ℝ)/3):=by norm_num
   nlinarith
  have hN_le_sq:(N:ℝ)≤(N:ℝ)^2/10000:=by
   have h12:(10^12:ℝ)≤(N:ℝ):=by exact_mod_cast hN_big
   nlinarith only[h12]
  linarith only[hbd,hTN,hN_le_sq,h53,h75,sq_nonneg (T.card:ℝ)]
 ·push Not at hstar
  by_cases hQ''1:Q''.card≤1
  ·have h1:(Q''.card:ℝ)≤1:=by exact_mod_cast hQ''1
   have h12:(10^12:ℝ)≤(N:ℝ):=by exact_mod_cast hN_big
   nlinarith only[h1,h12]
  have hQ''ne:Q''.Nonempty:=card_pos.mp (by omega)
  obtain⟨S₀,hS₀,hS₀_min⟩:=exists_min_image Q'' card hQ''ne
  have hS₀_ne:S₀.Nonempty:=by
   obtain⟨T,hT,hTS₀⟩:=exists_mem_ne (by omega:1< Q''.card) S₀
   obtain⟨l,hl,hl'⟩:=hQ''_sub.2 (Zc.mpr hS₀) (Zc.mpr hT) hTS₀.symm;obtain⟨a,_,_,hk',-,hX⟩:=Qn (S₀∩T) l hl hl'
   exact⟨a,(Zn.mp ((hX a).mpr ⟨0,hk',by simp⟩)).1⟩
  set k:=S₀.card;have hk3:3≤ k:=Wk hS₀_ne (hQspec S₀ (Za.mp hS₀).1).1
  by_cases hk_small:10000*k≤ Nat.sqrt N
  ·exact Vh N s₂ hN1 h1910a hs₂_ub Q'' S₀ hQ''_sub
    (fun S hS=>⟨(hQspec S (Za.mp hS).1).1,by have:=(Za.mp hS).2;omega⟩)
    hstar hS₀ hS₀_ne hk_small
  ·
   push Not at hk_small
   have hk_lb:(N:ℝ)^((1:ℝ)/2)/20000≤(k:ℝ):=by
    have h1:(Nat.sqrt N:ℝ)<10000*(k:ℝ):=by exact_mod_cast hk_small
    have h2:(59/60:ℝ)*(N:ℝ)^((1:ℝ)/2)≤(Nat.sqrt N:ℝ):=by push_cast [s₂] at hs₂_lb;linarith
    linarith
   have hN15:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/5):=by
    have hr:(N:ℝ)^((3:ℝ)/10)=(N:ℝ)^((1:ℝ)/5)*(N:ℝ)^((1:ℝ)/10):=by rw[←Real.rpow_add hN_pos];norm_num
    rw[hr] at h310
    exact le_of_mul_le_mul_right h310 (by positivity)
   have hk_big:5100≤ k:=by
    have hN12:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/2) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
    have hkR:(5100:ℝ)≤(k:ℝ):=by linarith
    exact_mod_cast hkR
   set q₀:=Nat.sqrt (Nat.sqrt N)
   have hq₀_lb:(N:ℝ)^((1:ℝ)/4)/2≤(q₀:ℝ):=by
    have h1:N<(Nat.sqrt N+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt N
    have h2:Nat.sqrt N<(q₀+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
    have hq1:10^3≤ q₀:=by
     rw[Nat.le_sqrt];exact le_trans (by norm_num) hsqrtN_ge
    have h2R:(Nat.sqrt N:ℝ)≤((q₀:ℝ)+1)^2:=by exact_mod_cast le_of_lt h2
    have h1R:(N:ℝ)≤(((q₀:ℝ)+1)^2+1)^2:=by
     have h1':(N:ℝ)≤((Nat.sqrt N:ℝ)+1)^2:=by exact_mod_cast le_of_lt h1
     nlinarith[sq_nonneg ((Nat.sqrt N:ℝ)+1)]
    have h4:(((q₀:ℝ)+1)^2+1)^2≤(2*(q₀:ℝ))^4:=by
     have hqR:(10^3:ℝ)≤(q₀:ℝ):=by exact_mod_cast hq1
     have h4a:((q₀:ℝ)+1)^2+1≤(2*(q₀:ℝ))^2:=by nlinarith only[hqR]
     have h4b:(0:ℝ)≤((q₀:ℝ)+1)^2+1:=by positivity
     calc (((q₀:ℝ)+1)^2+1)^2≤((2*(q₀:ℝ))^2)^2:=pow_le_pow_left₀ h4b h4a 2
       _=(2*(q₀:ℝ))^4:=by ring
    have hNle:(N:ℝ)≤(2*(q₀:ℝ))^(4:ℝ):=by
     rw[show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast];linarith
    have hr:=Real.rpow_le_rpow hN_pos.le hNle (show (0:ℝ)≤1/4 by norm_num)
    rw[←Real.rpow_mul (by positivity:(0:ℝ)≤2*(q₀:ℝ))] at hr
    norm_num at hr;linarith
   have hq₀_ub:(q₀:ℝ)≤(N:ℝ)^((1:ℝ)/4):=by
    have h1:q₀^4≤ N:=by
     have a:q₀^2≤ Nat.sqrt N:=by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
     have b:(Nat.sqrt N)^2≤ N:=by simpa [sq] using Nat.sqrt_le N
     calc q₀^4=(q₀^2)^2:=by ring
       _≤(Nat.sqrt N)^2:=Nat.pow_le_pow_left a 2
       _≤ N:=b
    have h1R:((q₀:ℝ))^(4:ℝ)≤(N:ℝ):=by
     rw[show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
     exact_mod_cast h1
    have hr:=Real.rpow_le_rpow (by positivity) h1R (show (0:ℝ)≤1/4 by norm_num)
    rw[←Real.rpow_mul (Nat.cast_nonneg q₀)] at hr;norm_num at hr;exact hr
   have hq₀_pos:1≤ q₀:=by
    have hq1:10^3≤ q₀:=by rw[Nat.le_sqrt];exact le_trans (by norm_num) hsqrtN_ge
    omega
   have hk_4q₀:4*q₀+4≤ k:=by
    have hN14:(10^22:ℝ)≤(N:ℝ)^((1:ℝ)/4) :=hN15.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
    have hsq:(N:ℝ)^((1:ℝ)/4)*(N:ℝ)^((1:ℝ)/4)=(N:ℝ)^((1:ℝ)/2):=by rw[←Real.rpow_add hN_pos];norm_num
    have hN14_le:4*(N:ℝ)^((1:ℝ)/4)+4≤(N:ℝ)^((1:ℝ)/2)/20000:=by nlinarith only[hN14,hsq]
    have:(4*q₀+4:ℝ)≤(k:ℝ):=by linarith
    exact_mod_cast this
   set T:=Nat.ceil ((512:ℝ)^3*(N:ℝ)^((1:ℝ)/5))
   have hT_pos:1≤ T:=by
    have h1:(1:ℝ)≤(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5):=by
     have:(1:ℝ)≤(N:ℝ)^((1:ℝ)/5):=Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
     linarith
    have hTc:(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5)≤(T:ℝ):=Nat.le_ceil _
    have h1T:(1:ℝ)≤(T:ℝ):=by linarith
    exact_mod_cast h1T
   have hT_bd:∀ L∈Icc 1 N,L.divisors.card≤ T:=by
    intro L hL;have h1:=Xj L (Zb.mp hL).1
    have h2:(L:ℝ)^((1:ℝ)/5)≤(N:ℝ)^((1:ℝ)/5) :=Real.rpow_le_rpow (Nat.cast_nonneg L) (by exact_mod_cast (Zb.mp hL).2) (by norm_num)
    have h3:(L.divisors.card:ℝ)≤(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5) :=h1.trans (Zp h2 (by positivity))
    have h4:(L.divisors.card:ℝ)≤(T:ℝ):=h3.trans (Nat.le_ceil _);exact_mod_cast h4
   have hT_ub:(T:ℝ)≤(512:ℝ)^3*(N:ℝ)^((1:ℝ)/5)+1 :=le_of_lt (Nat.ceil_lt_add_one (by positivity))
   have hQ''_spec:∀ S∈Q'',¬ IsAP S/\k≤ S.card/\S.card< s₂:=fun S hS =>
    ⟨(hQspec S (Za.mp hS).1).1,hS₀_min S hS,by have:=(Za.mp hS).2;omega⟩
   obtain⟨hQnear_bd,hQmid_bd⟩:=Xk N k s₂ q₀ hN_big h310 hlog100
    hs₂_ub hk_lb hk_big hq₀_pos hq₀_lb hq₀_ub hk_4q₀ Q'' hQ''_sub hQ''_spec
   obtain⟨hQrA_bd,hQrB_bd⟩:=Xv N k T hN_big h310 h195 hlog20
    hk_lb hk_big hT_pos hT_bd hT_ub Q'' hQ''_sub (fun S hS=>hS₀_min S hS)
   set Q_near:=Q''.filter (fun S=>S.card-Qc S≤ q₀)
   set Q_mid:=Q''.filter (fun S=>q₀< S.card-Qc S/\100*(S.card-Qc S)< S.card)
   set Q_rA:=Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\4*T*Qc S+8≤ S.card)
   set Q_rB:=Q''.filter (fun S=>S.card≤100*(S.card-Qc S)/\¬ (4*T*Qc S+8≤ S.card))
   have hQ''_cov:Q''⊆Q_near∪Q_mid∪Q_rA∪Q_rB:=by
    intro S hS
    by_cases h1:S.card-Qc S≤ q₀
    ·exact Ze _ (Ze _ (Ze _ (Za.mpr ⟨hS,h1⟩)))
    ·by_cases h2:100*(S.card-Qc S)< S.card
     ·exact Ze _ (Ze _ (Zg _
       (Za.mpr ⟨hS,by omega,h2⟩)))
     ·by_cases h3:4*T*Qc S+8≤ S.card
      ·exact Ze _ (Zg _ (Za.mpr ⟨hS,by omega,h3⟩))
      ·exact Zg _ (Za.mpr ⟨hS,by omega,h3⟩)
   have htot:Q''.card≤ Q_near.card+Q_mid.card+Q_rA.card+Q_rB.card:=by have h1:=(Zm hQ''_cov).trans (Yh _ _);have h2:=Yh (Q_near∪Q_mid) Q_rA;have h3:=Yh Q_near Q_mid;omega
   have htotR:(Q''.card:ℝ)≤(Q_near.card:ℝ)+(Q_mid.card:ℝ)+(Q_rA.card:ℝ)+(Q_rB.card:ℝ):=by exact_mod_cast htot
   linarith

end Szabo272
