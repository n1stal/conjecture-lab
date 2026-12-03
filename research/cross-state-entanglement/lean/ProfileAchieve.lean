module
public import IidTypes
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m N:ℕ}{q:Coeff m}

def approxTerm (y:ℝ) (p:ℝ×ℝ×ℝ):ℝ:=
    chooseExp p.1 p.2.2+chooseExp p.2.1 p.2.2+p.2.2*Real.log (y*y)

theorem approxTerm_continuous (y:ℝ):Continuous (approxTerm y):=by
  unfold approxTerm
  apply Continuous.add
  · apply Continuous.add
    · exact chooseExp_continuous.comp (continuous_fst.prodMk (continuous_snd.snd))
    · exact chooseExp_continuous.comp (continuous_snd.fst.prodMk (continuous_snd.snd))
  · exact continuous_snd.snd.mul continuous_const

theorem commonRadius{I:Type}[Fintype I][Nonempty I] (r:I→ℝ) (hr:∀i,0<r i):
    ∃δ:ℝ,0<δ∧∀i,δ≤r i:=by
  classical
  let S:=univ.image r
  have hs:S.Nonempty:=univ_nonempty.image _
  let δ:=S.min' hs
  obtain ⟨i,_,hi⟩:=mem_image.mp (min'_mem S hs)
  refine ⟨δ,by unfold δ;rw[←hi];exact hr i,fun j=>min'_le S _ (mem_image_of_mem _ (mem_univ j))⟩

theorem rateTerm_radius (hm:0<m) (c:RateRoot q){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∀i:Fin m,∀p:ℝ×ℝ×ℝ,
      |p.1-c.b i|≤δ→|p.2.1-c.a*q i|≤δ→|p.2.2-c.s i|≤δ→
      approxTerm (c.y i) p≥approxTerm (c.y i) (c.b i,c.a*q i,c.s i)-η/(2*((m:ℝ)+1)):=by
  let ε:=η/(2*((m:ℝ)+1))
  have hε:0<ε:=div_pos hη (by positivity)
  have h (i:Fin m):∃d:ℝ,0<d∧∀p:ℝ×ℝ×ℝ,
      dist p (c.b i,c.a*q i,c.s i)<d→
      dist (approxTerm (c.y i) p) (approxTerm (c.y i) (c.b i,c.a*q i,c.s i))<ε:=
    Metric.continuousAt_iff.mp (approxTerm_continuous (c.y i)).continuousAt ε hε
  choose d hd hclose using h
  letI : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  obtain ⟨δ,hδ,hδi⟩:=commonRadius d hd
  refine ⟨δ/2,by positivity,?_⟩
  intro i p h1 h2 h3
  have hdist:dist p (c.b i,c.a*q i,c.s i)<d i:=by
    rw[Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    simp only[Real.dist_eq]
    refine ⟨lt_of_le_of_lt h1 (by linarith[hδi i]),lt_of_le_of_lt h2 (by linarith[hδi i]),
      lt_of_le_of_lt h3 (by linarith[hδi i])⟩
  have hv:=hclose i p hdist
  rw[Real.dist_eq,abs_lt] at hv
  linarith[hv.1]

theorem s_active_slack (hp:∀i,0<q i) (c:RateRoot q) (i:Fin m) (hs:0<c.s i):
    0<min (c.b i-c.s i) (c.a*q i-c.s i):=by
  rw[c.b_sub_s]
  exact lt_min (div_pos hs c.x_pos) (c.s_residual_pos hp i)

def flipChoice (c:RateRoot q) (N:ℕ) (i:Fin m):ℕ:=⌊(N:ℝ)*c.s i⌋₊

theorem flipChoice_le (c:RateRoot q) (N:ℕ) (i:Fin m):
    (flipChoice c N i:ℝ)≤(N:ℝ)*c.s i:=Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (c.s_nonneg i))
theorem flipChoice_close (c:RateRoot q){N:ℕ}(hN:0<N) (i:Fin m):
    |(flipChoice c N i:ℝ)/(N:ℝ)-c.s i|<1/(N:ℝ):=by
  have hNp:0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hlo:=Nat.lt_floor_add_one ((N:ℝ)*c.s i)
  rw[abs_lt]
  constructor
  · have hd:(flipChoice c N i:ℝ)/(N:ℝ)-c.s i=
        ((flipChoice c N i:ℝ)-c.s i*(N:ℝ))/(N:ℝ):=by
      field_simp[hNp.ne'] <;> ring
    rw[hd,←neg_div]
    apply div_lt_div_of_pos_right _ hNp
    have he:(N:ℝ)*c.s i<(flipChoice c N i:ℝ)+1:=hlo
    linarith only[he,mul_comm (c.s i) (N:ℝ)]
  · have hle:=flipChoice_le c N i
    have he:(flipChoice c N i:ℝ)/(N:ℝ)≤c.s i:=(div_le_iff₀ hNp).2 (by nlinarith only[hle])
    linarith[one_div_pos.mpr hNp]

theorem near_counts (hN:0<N) (c:RateRoot q){δ:ℝ}{t:CT m N}(ht:iidNear q c.a c.b δ t) (i:Fin m):
    |((t.1 i).val:ℝ)/(N:ℝ)-c.b i|≤δ∧|((t.2 i).val:ℝ)/(N:ℝ)-c.a*q i|≤δ:=by
  have hp:0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hA:=ht (i,true)
  have hB:=ht (i,false)
  change |((t.1 i).val:ℝ)-(N:ℝ)*c.b i|≤δ*(N:ℝ) at hA
  change |((t.2 i).val:ℝ)-(N:ℝ)*(c.a*q i)|≤δ*(N:ℝ) at hB
  constructor
  · have hd:((t.1 i).val:ℝ)/(N:ℝ)-c.b i=
        (((t.1 i).val:ℝ)-(N:ℝ)*c.b i)/(N:ℝ):=by field_simp[hp.ne'] <;> ring
    rw[hd,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hA
  · have hd:((t.2 i).val:ℝ)/(N:ℝ)-c.a*q i=
        (((t.2 i).val:ℝ)-(N:ℝ)*(c.a*q i))/(N:ℝ):=by field_simp[hp.ne'] <;> ring
    rw[hd,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hB

theorem choose_log_penalty (m:ℕ){η:ℝ}(hη:0<η):
    ∃N0:ℕ,∀N≥N0,0<N∧2*(m:ℝ)*Real.log ((N:ℝ)+1)≤η*(N:ℝ)/2:=by
  obtain ⟨n,hn⟩:=exists_nat_gt ((16*(m:ℝ)/η)^2+1)
  refine ⟨n,fun N hN=>?_⟩
  have hNr:(n:ℝ)≤N:=by exact_mod_cast hN
  have hgt:(16*(m:ℝ)/η)^2+1<(N:ℝ):=hn.trans_le hNr
  have hp:0<(N:ℝ):=by nlinarith only[hgt,sq_nonneg (16*(m:ℝ)/η)]
  have hp':0<N:=Nat.cast_pos.mp hp
  have hroot:16*(m:ℝ)/η≤Real.sqrt (N:ℝ):=by
    apply (Real.le_sqrt (by positivity) hp.le).2
    linarith
  have hbig:Real.sqrt ((N:ℝ)+1)≤2*Real.sqrt (N:ℝ):=by
    have he:(N:ℝ)+1≤4*(N:ℝ):=by
      have h1:1≤(N:ℝ):=by exact_mod_cast hp'
      linarith
    calc
      _≤Real.sqrt (4*(N:ℝ)):=Real.sqrt_le_sqrt he
      _=_:=by
        rw[Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
        have h4:Real.sqrt (4:ℝ)=2:=by
          rw[show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
        rw[h4]
  have hlog:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : 0<(N:ℝ)+1))
  rw[Real.log_sqrt (by positivity : 0≤(N:ℝ)+1)] at hlog
  have hl:Real.log ((N:ℝ)+1)≤4*Real.sqrt (N:ℝ):=by linarith
  have hmul:=mul_le_mul_of_nonneg_left hl (show 0≤2*(m:ℝ) by positivity)
  have hscale:=mul_le_mul_of_nonneg_right hroot hη.le
  have hscale':16*(m:ℝ)≤η*Real.sqrt (N:ℝ):=by
    have he:16*(m:ℝ)/η*η=16*(m:ℝ):=div_mul_cancel₀ _ hη.ne'
    nlinarith only[hscale,he]
  have hfinal:=mul_le_mul_of_nonneg_right hscale' (Real.sqrt_nonneg (N:ℝ))
  rw[mul_assoc η,←pow_two,Real.sq_sqrt hp.le] at hfinal
  exact ⟨hp',by linarith⟩

theorem type_log_lower (c:RateRoot q) (t:CT m N) (j:Fin m→ℕ)
    (hj:∀i,j i≤min (t.1 i).val (t.2 i).val)
    (hzero:∀i,c.y i=0→j i=0):
    Real.log (typeRowValue c.y t)≥∑i:Fin m,
      (chooseExp ((t.1 i).val:ℝ) (j i:ℝ)+chooseExp ((t.2 i).val:ℝ) (j i:ℝ)+
        (j i:ℝ)*Real.log (c.y i*c.y i))-2*(m:ℝ)*Real.log ((N:ℝ)+1):=by
  let U (i:Fin m):ℝ:=((t.1 i).val.choose (j i):ℝ)*((t.2 i).val.choose (j i):ℝ)*(c.y i)^(2*j i)
  have hu (i:Fin m):0<U i:=by
    have hA:0<((t.1 i).val.choose (j i):ℝ):=Nat.cast_pos.mpr (Nat.choose_pos ((hj i).trans (min_le_left _ _)))
    have hB:0<((t.2 i).val.choose (j i):ℝ):=Nat.cast_pos.mpr (Nat.choose_pos ((hj i).trans (min_le_right _ _)))
    have hy:0<(c.y i)^(2*j i):=by
      by_cases h:c.y i=0
      · rw[hzero i h,mul_zero,pow_zero];norm_num
      · exact pow_pos (lt_of_le_of_ne (c.y_nonneg i) (Ne.symm h)) _
    exact mul_pos (mul_pos hA hB) hy
  have hprod:0<∏i:Fin m,U i:=Finset.prod_pos fun i _=>hu i
  have hL:=Real.log_le_log hprod (typeRowValue_term c.y c.y_nonneg t j hj)
  rw[Real.log_prod (fun i _=>(hu i).ne')] at hL
  have hterm (i:Fin m):
      chooseExp ((t.1 i).val:ℝ) (j i:ℝ)+chooseExp ((t.2 i).val:ℝ) (j i:ℝ)+(j i:ℝ)*Real.log (c.y i*c.y i)-
      2*Real.log ((N:ℝ)+1)≤Real.log (U i):=by
    have hA:=log_choose_lower (t.1 i).val (j i) ((hj i).trans (min_le_left _ _))
    have hB:=log_choose_lower (t.2 i).val (j i) ((hj i).trans (min_le_right _ _))
    have hNA:((t.1 i).val:ℝ)≤N:=by exact_mod_cast Nat.le_of_lt_succ (t.1 i).isLt
    have hNB:((t.2 i).val:ℝ)≤N:=by exact_mod_cast Nat.le_of_lt_succ (t.2 i).isLt
    have hpA:=Real.log_le_log (by positivity : 0<((t.1 i).val:ℝ)+1) (by linarith : ((t.1 i).val:ℝ)+1≤(N:ℝ)+1)
    have hpB:=Real.log_le_log (by positivity : 0<((t.2 i).val:ℝ)+1) (by linarith : ((t.2 i).val:ℝ)+1≤(N:ℝ)+1)
    unfold U
    have ha:((t.1 i).val.choose (j i):ℝ)≠0:=by exact_mod_cast Nat.choose_ne_zero ((hj i).trans (min_le_left _ _))
    have hb:((t.2 i).val.choose (j i):ℝ)≠0:=by exact_mod_cast Nat.choose_ne_zero ((hj i).trans (min_le_right _ _))
    have hy:(c.y i)^(2*j i)≠0:=by
      intro h
      have he:U i=0:=by unfold U;rw[h,mul_zero]
      exact (hu i).ne' he
    rw[Real.log_mul (mul_ne_zero ha hb) hy,Real.log_mul ha hb,Real.log_pow,←pow_two,Real.log_pow,Nat.cast_mul]
    norm_num
    linarith
  have ht:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin m)))=>hterm i)
  rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  linarith

/-- For all sufficiently large block lengths simultaneously, every
local type a fixed distance from the iid frequencies has a large enough
PPT acceptance row. Handles inactive b_i=s_i=y_i=0 without a spurious
0-log singularity. -/
theorem good_type_rate (hm:0<m) (hp:∀i,0<q i) (c:RateRoot q){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∃N0:ℕ,∀N≥N0,∀t:CT m N,iidNear q c.a c.b δ t→
      Real.exp ((N:ℝ)*(c.rate-η))≤typeRowValue c.y t:=by
  obtain ⟨d,hd,hcont⟩:=rateTerm_radius hm c hη
  let r (i:Fin m):ℝ:=if 0<c.s i then min d (min (c.b i-c.s i) (c.a*q i-c.s i)) else d
  have hr (i:Fin m):0<r i:=by unfold r;split_ifs with h;exact lt_min hd (s_active_slack hp c i h);exact hd
  letI:Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  obtain ⟨δ0,hδ0,hδ0i⟩:=commonRadius r hr
  let δ:=δ0/2
  have hδ:0<δ:=by positivity
  obtain ⟨N1,hN1⟩:=choose_log_penalty m hη
  obtain ⟨N2,hN2⟩:=exists_nat_gt (1/δ)
  refine ⟨δ,hδ,max N1 N2,?_⟩
  intro N hN t ht
  have hN1':N1≤N:=(le_max_left _ _).trans hN
  obtain ⟨hNp,hpenalty⟩:=hN1 N hN1'
  have hNr:0<(N:ℝ):=Nat.cast_pos.mpr hNp
  have hN2':(N2:ℝ)≤N:=by exact_mod_cast (le_max_right N1 N2).trans hN
  have hf:(1/(N:ℝ))<δ:=by
    have h:= (div_lt_iff₀ hδ).1 (hN2.trans_le hN2')
    exact (div_lt_iff₀ hNr).2 (by linarith[mul_comm δ (N:ℝ)])
  let j:=flipChoice c N
  have hj (i:Fin m):j i≤min (t.1 i).val (t.2 i).val:=by
    by_cases h:c.s i=0
    · unfold j flipChoice;rw[h,mul_zero,Nat.floor_zero];exact Nat.zero_le _
    · have hs:0<c.s i:=lt_of_le_of_ne (c.s_nonneg i) (Ne.symm h)
      have hδ':δ≤min (c.b i-c.s i) (c.a*q i-c.s i):=by
        have h0:=hδ0i i
        simp[r,hs] at h0
        unfold δ
        exact le_min (by linarith only[h0.2.1,hδ0]) (by linarith only[h0.2.2,hδ0])
      obtain ⟨hA,hB⟩:=near_counts hNp c ht i
      have hAs: c.s i≤((t.1 i).val:ℝ)/(N:ℝ):=by
        have h1:δ≤c.b i-c.s i:=hδ'.trans (min_le_left _ _)
        linarith[(abs_le.mp hA).1]
      have hBs: c.s i≤((t.2 i).val:ℝ)/(N:ℝ):=by
        have h1:δ≤c.a*q i-c.s i:=hδ'.trans (min_le_right _ _)
        linarith[(abs_le.mp hB).1]
      have hA':(N:ℝ)*c.s i≤((t.1 i).val:ℝ):=by have h:=(le_div_iff₀ hNr).1 hAs;simpa[mul_comm] using h
      have hB':(N:ℝ)*c.s i≤((t.2 i).val:ℝ):=by have h:=(le_div_iff₀ hNr).1 hBs;simpa[mul_comm] using h
      exact le_min (by exact_mod_cast (flipChoice_le c N i).trans hA') (by exact_mod_cast (flipChoice_le c N i).trans hB')
  have hz (i:Fin m) (hi:c.y i=0):j i=0:=by
    have hsq:=c.y_sq i
    rw[hi,zero_mul] at hsq
    have hs:c.s i=0:=by have h:= (div_eq_zero_iff.mp hsq.symm);exact h.resolve_right c.S_pos.ne'
    unfold j flipChoice;rw[hs,mul_zero,Nat.floor_zero]
  have hlocal (i:Fin m):
      approxTerm (c.y i) (((t.1 i).val:ℝ)/(N:ℝ),((t.2 i).val:ℝ)/(N:ℝ),(j i:ℝ)/(N:ℝ))≥
        approxTerm (c.y i) (c.b i,c.a*q i,c.s i)-η/(2*((m:ℝ)+1)):=by
    have hδd:δ≤d:=by
      have h0:=hδ0i i
      unfold r at h0
      split_ifs at h0
      · exact (by unfold δ;linarith : δ≤δ0).trans (h0.trans (min_le_left _ _))
      · unfold δ;linarith
    obtain ⟨hA,hB⟩:=near_counts hNp c ht i
    exact hcont i _ (hA.trans hδd) (hB.trans hδd) ((flipChoice_close c hNp i).le.trans (hf.le.trans hδd))
  have hs:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin m)))=>hlocal i)
  rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he:(∑i:Fin m,approxTerm (c.y i) (c.b i,c.a*q i,c.s i))=c.rate:=c.typeRate_eq hp
  rw[he] at hs
  have herr:(m:ℝ)*(η/(2*((m:ℝ)+1)))≤η/2:=by
    have H:0<2*((m:ℝ)+1):=by positivity
    rw[←mul_div_assoc]
    apply (div_le_iff₀ H).2
    nlinarith only[hη]
  have hsum:(N:ℝ)*(c.rate-η/2)≤
      ∑i:Fin m,(chooseExp ((t.1 i).val:ℝ) (j i:ℝ)+chooseExp ((t.2 i).val:ℝ) (j i:ℝ)+
         (j i:ℝ)*Real.log (c.y i*c.y i)):=by
    have hlow:c.rate-η/2≤∑i:Fin m,
        approxTerm (c.y i) (((t.1 i).val:ℝ)/(N:ℝ),((t.2 i).val:ℝ)/(N:ℝ),(j i:ℝ)/(N:ℝ)):=by
      linarith only[hs,herr]
    have H:=mul_le_mul_of_nonneg_left hlow hNr.le
    rw[mul_sum] at H
    apply H.trans_eq
    apply sum_congr rfl
    intro i _
    unfold approxTerm
    have ha:0≤(j i:ℝ)/(N:ℝ):=by positivity
    have hA:(j i:ℝ)/(N:ℝ)≤((t.1 i).val:ℝ)/(N:ℝ):=div_le_div_of_nonneg_right (by exact_mod_cast (hj i).trans (min_le_left _ _)) hNr.le
    have hB:(j i:ℝ)/(N:ℝ)≤((t.2 i).val:ℝ)/(N:ℝ):=div_le_div_of_nonneg_right (by exact_mod_cast (hj i).trans (min_le_right _ _)) hNr.le
    have ha1:=chooseExp_scale hNr ha hA
    have hb1:=chooseExp_scale hNr ha hB
    rw[mul_div_cancel₀ _ hNr.ne',mul_div_cancel₀ _ hNr.ne'] at ha1 hb1
    rw[ha1,hb1]
    field_simp[hNr.ne']<;>ring
  have hL:=type_log_lower c t j hj hz
  apply (Real.le_log_iff_exp_le (by linarith[typeRowValue_ge_one c.y c.y_nonneg t])).1
  nlinarith only[hsum,hL,hpenalty]

/-- Exact physical asymptotic achievability with an explicit
exponentially small error. The rate loss can be arbitrarily small. -/
theorem profile_fidelity_lower (hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (c:RateRoot q){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∃N0:ℕ,∀N≥N0,∀K:ℕ,1<K→(K:ℝ)≤Real.exp ((N:ℝ)*(c.rate-η))→
      ∃p:Protocol m (finWire K) (finWire K) N,
      pairing (phi K) (run (actual q) p)≥
        1-4*(m:ℝ)*Real.exp (-(min (δ/2) (1/2))*δ*(N:ℝ)/2):=by
  classical
  obtain ⟨δ,hδ,N0,hN0⟩:=good_type_rate hm hp c hη
  refine ⟨δ,hδ,N0,?_⟩
  intro N hN K hK hR
  let S:Finset (CT m N):=univ.filter (iidNear q c.a c.b δ)
  have hS (t:CT m N) (ht:t∈S):(K:ℝ)≤typeRowValue c.y t:=
    hR.trans (hN0 N hN t (mem_filter.mp ht).2)
  obtain ⟨p,hp'⟩:=type_protocol_lower hq c.a_pos.le c.b_nonneg c.a_b_sum c.y c.y_nonneg c.y_le_one c.y_sum_sq hK S hS
  refine ⟨p,?_⟩
  rw[hp']
  have hmass:=iid_atypical_mass (N:=N) hq c.a_pos.le c.b_nonneg c.a_b_sum hδ
  have htotal:=typeMass_sum (wordTensor (pairState q c.a c.b) N)
  rw[trR_density (wordTensor_density (pairState_density hq c.a_pos.le c.b_nonneg c.a_b_sum) N)] at htotal
  have hpartition:∑t∈S,typeMass t (wordTensor (pairState q c.a c.b) N)+
    (∑t∈univ.filter (fun t:CT m N=>¬iidNear q c.a c.b δ t),typeMass t (wordTensor (pairState q c.a c.b) N))=1:=by
    unfold S
    rw[sum_filter_add_sum_filter_not,htotal]
  linarith

#print axioms choose_log_penalty
#print axioms type_log_lower
#print axioms good_type_rate
#print axioms profile_fidelity_lower
end
end General
end PlatypusPPT
