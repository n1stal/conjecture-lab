module
public import CrossDistillConverse
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
namespace Cross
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

variable {m N:ℕ}{w:Weights m}

theorem rateTerm_radius (hm:0<m) (c:Root w){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∀i:Fin m,∀p:ℝ×ℝ×ℝ,
      |p.1-w.beta i|≤δ→|p.2.1-w.alpha i|≤δ→|p.2.2-c.s i|≤δ→
      approxTerm (c.y i) p≥approxTerm (c.y i) (w.beta i,w.alpha i,c.s i)-η/(2*((m:ℝ)+1)):=by
  let ε:=η/(2*((m:ℝ)+1))
  have hε:0<ε:=div_pos hη (by positivity)
  have h (i:Fin m):∃d:ℝ,0<d∧∀p:ℝ×ℝ×ℝ,
      dist p (w.beta i,w.alpha i,c.s i)<d→
      dist (approxTerm (c.y i) p) (approxTerm (c.y i) (w.beta i,w.alpha i,c.s i))<ε:=
    Metric.continuousAt_iff.mp (approxTerm_continuous (c.y i)).continuousAt ε hε
  choose d hd hclose using h
  letI : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  obtain ⟨δ,hδ,hδi⟩:=commonRadius d hd
  refine ⟨δ/2,by positivity,?_⟩
  intro i p h1 h2 h3
  have hdist:dist p (w.beta i,w.alpha i,c.s i)<d i:=by
    rw[Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    simp only[Real.dist_eq]
    refine ⟨lt_of_le_of_lt h1 (by linarith[hδi i]),lt_of_le_of_lt h2 (by linarith[hδi i]),
      lt_of_le_of_lt h3 (by linarith[hδi i])⟩
  have hv:=hclose i p hdist
  rw[Real.dist_eq,abs_lt] at hv
  linarith[hv.1]

theorem s_active_slack (c:Root w) (i:Fin m) (hs:0<c.s i):
    0<min (w.beta i-c.s i) (w.alpha i-c.s i):=
  lt_min (c.B_pos i ((c.s_pos_iff i).1 hs).2) (c.A_pos i ((c.s_pos_iff i).1 hs).1)

def flipChoice (c:Root w) (N:ℕ) (i:Fin m):ℕ:=⌊(N:ℝ)*c.s i⌋₊

theorem flipChoice_le (c:Root w) (N:ℕ) (i:Fin m):
    (flipChoice c N i:ℝ)≤(N:ℝ)*c.s i:=Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (c.nonneg i))
theorem flipChoice_close (c:Root w){N:ℕ}(hN:0<N) (i:Fin m):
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

theorem near_counts_all (hN:0<N){δ:ℝ}{t:CT m N}
    (ht:iidNear w.q w.a w.beta δ t) (i:Fin m):
    |((t.1 i).val:ℝ)/(N:ℝ)-w.beta i|≤δ∧|((t.2 i).val:ℝ)/(N:ℝ)-w.alpha i|≤δ:=by
  have hp:0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hA:=ht (i,true)
  have hB:=ht (i,false)
  change |((t.1 i).val:ℝ)-(N:ℝ)*w.beta i|≤δ*(N:ℝ) at hA
  change |((t.2 i).val:ℝ)-(N:ℝ)*(w.a*w.q i)|≤δ*(N:ℝ) at hB
  rw[w.aq_all i] at hB
  constructor
  · have hd:((t.1 i).val:ℝ)/(N:ℝ)-w.beta i=
        (((t.1 i).val:ℝ)-(N:ℝ)*w.beta i)/(N:ℝ):=by field_simp[hp.ne'] <;> ring
    rw[hd,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hA
  · have hd:((t.2 i).val:ℝ)/(N:ℝ)-w.alpha i=
        (((t.2 i).val:ℝ)-(N:ℝ)*w.alpha i)/(N:ℝ):=by field_simp[hp.ne'] <;> ring
    rw[hd,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hB

theorem near_counts (hN:0<N) (ha:0<w.a){δ:ℝ}{t:CT m N}
    (ht:iidNear w.q w.a w.beta δ t) (i:Fin m):
    |((t.1 i).val:ℝ)/(N:ℝ)-w.beta i|≤δ∧|((t.2 i).val:ℝ)/(N:ℝ)-w.alpha i|≤δ:=
  near_counts_all hN ht i

theorem type_log_lower (c:Root w) (t:CT m N) (j:Fin m→ℕ)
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
theorem good_type_rate (hm:0<m) (ha:0<w.a) (c:Root w){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∃N0:ℕ,∀N≥N0,∀t:CT m N,iidNear w.q w.a w.beta δ t→
      Real.exp ((N:ℝ)*(c.rate-η))≤typeRowValue c.y t:=by
  obtain ⟨d,hd,hcont⟩:=rateTerm_radius hm c hη
  let r (i:Fin m):ℝ:=if 0<c.s i then min d (min (w.beta i-c.s i) (w.alpha i-c.s i)) else d
  have hr (i:Fin m):0<r i:=by unfold r;split_ifs with h;exact lt_min hd (s_active_slack c i h);exact hd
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
    · have hs:0<c.s i:=lt_of_le_of_ne (c.nonneg i) (Ne.symm h)
      have hδ':δ≤min (w.beta i-c.s i) (w.alpha i-c.s i):=by
        have h0:=hδ0i i
        simp[r,hs] at h0
        unfold δ
        exact le_min (by linarith only[h0.2.1,hδ0]) (by linarith only[h0.2.2,hδ0])
      obtain ⟨hA,hB⟩:=near_counts hNp ha ht i
      have hAs: c.s i≤((t.1 i).val:ℝ)/(N:ℝ):=by
        have h1:δ≤w.beta i-c.s i:=hδ'.trans (min_le_left _ _)
        linarith[(abs_le.mp hA).1]
      have hBs: c.s i≤((t.2 i).val:ℝ)/(N:ℝ):=by
        have h1:δ≤w.alpha i-c.s i:=hδ'.trans (min_le_right _ _)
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
        approxTerm (c.y i) (w.beta i,w.alpha i,c.s i)-η/(2*((m:ℝ)+1)):=by
    have hδd:δ≤d:=by
      have h0:=hδ0i i
      unfold r at h0
      split_ifs at h0
      · exact (by unfold δ;linarith : δ≤δ0).trans (h0.trans (min_le_left _ _))
      · unfold δ;linarith
    obtain ⟨hA,hB⟩:=near_counts hNp ha ht i
    exact hcont i _ (hA.trans hδd) (hB.trans hδd) ((flipChoice_close c hNp i).le.trans (hf.le.trans hδd))
  have hs:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin m)))=>hlocal i)
  rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he:(∑i:Fin m,approxTerm (c.y i) (w.beta i,w.alpha i,c.s i))=c.rate:=c.typeRate_eq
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

/-- Actual PPT distillation from the given cross density, all local
types harvested by one positive effect and a valid isotropic map. -/
theorem state_fidelity_lower (w:Weights m)(hw:w.entangled)(c:Root w){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∃N0:ℕ,∀N≥N0,∀K:ℕ,1<K→(K:ℝ)≤Real.exp ((N:ℝ)*(c.rate-η))→
      ∃L:DistillMap m N K,PPTMap L∧distillFidelity w L≥
        1-4*(m:ℝ)*Real.exp (-(min (δ/2) (1/2))*δ*(N:ℝ)/2):=by
  classical
  have hm:0<m:=by obtain ⟨i,_⟩:=hw;exact Nat.zero_lt_of_lt i.isLt
  have ha:=w.a_pos hw
  have hq:=w.q_prob ha
  obtain ⟨δ,hδ,N0,hN0⟩:=good_type_rate hm ha c hη
  refine ⟨δ,hδ,N0,?_⟩
  intro N hN K hK hR
  let S:Finset (CT m N):=univ.filter (iidNear w.q w.a w.beta δ)
  have hS (t:CT m N) (ht:t∈S):(K:ℝ)≤typeRowValue c.y t:=
    hR.trans (hN0 N hN t (mem_filter.mp ht).2)
  let E:=∑t∈S,normalizedTypeEffect c.y t
  have hE:=combine_type_effects S (normalizedTypeEffect c.y)
    (div_nonneg zero_le_one (Nat.cast_nonneg K))
    (fun t _=>normType_psd c.y c.y_nonneg c.y_le_one t)
    (fun t ht=>by simpa only[Complex.ofReal_div,Complex.ofReal_one] using
        normType_pt c.y c.y_nonneg c.y_sum_sq t (by omega:0<K) (hS t ht))
  refine ⟨distill K E,distill_PPT hK hE.1 hE.2,?_⟩
  unfold distillFidelity
  rw[distill_fidelity hK,state_as_pair w ha]
  unfold E
  rw[pairing_finset_left]
  simp_rw[normType_pair c.y c.y_nonneg c.y_le_one hq ha.le w.beta_nonneg w.a_beta_total]
  have hmass:=iid_atypical_mass (N:=N) hq ha.le w.beta_nonneg w.a_beta_total hδ
  have htotal:=typeMass_sum (wordTensor (pairState w.q w.a w.beta) N)
  rw[trR_density (wordTensor_density (pairState_density hq ha.le w.beta_nonneg w.a_beta_total) N)] at htotal
  have hpartition:∑t∈S,typeMass t (wordTensor (pairState w.q w.a w.beta) N)+
    (∑t∈univ.filter (fun t:CT m N=>¬iidNear w.q w.a w.beta δ t),typeMass t (wordTensor (pairState w.q w.a w.beta) N))=1:=by
    unfold S
    rw[sum_filter_add_sum_filter_not,htotal]
  linarith

#print axioms good_type_rate
#print axioms state_fidelity_lower
end
end Cross
end General
end PlatypusPPT
