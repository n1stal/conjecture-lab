module
public import CrossTilting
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
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m N K:ℕ}{w:Weights m}

abbrev DistillMap (m N K:ℕ):Type:=QMap (WordPair m N) (Target K)

def distillFidelity (w:Weights m) (L:DistillMap m N K):ℝ:=
  pairing (phi K) (L (wordTensor w.state N))

/-- Literal operational distillation rate in nats, with arbitrary
finite complex PPT-preserving CPTP map on the actual input state. -/
def DistillAchievable (w:Weights m) (R:ℝ):Prop:=
  ∀ε:ℝ,0<ε→∃N0:ℕ,∀N≥N0,∃K:ℕ,0<K∧
    Real.exp ((N:ℝ)*(R-ε))≤(K:ℝ)∧
    ∃L:DistillMap m N K,PPTMap L∧1-ε≤distillFidelity w L

theorem overlap_budget {X:Op (Target K)}{b:ℝ}(hK:0<K)(hb:budget (pt X) b):
    pairing (phi K) X≤b/(K:ℝ):=by
  have h:=budget_pair_le hb (swapK_bounded K)
  have e:pairing (phi K) X=(1/(K:ℝ))*pairing (swapK K) (pt X):=by
    calc
      _=pairing (pt (phi K)) (pt X):=by rw[pairing_pt,pt_pt]
      _=_:=by rw[pt_phi,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div,pairing_smul_left]
  rw[e]
  simpa[div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (Nat.cast_nonneg K))

theorem overlap_PPT {X:Op (Target K)}(hK:0<K)(hX:density X)(hP:(pt X).PosSemidef):
    pairing (phi K) X≤1/(K:ℝ):=by
  apply overlap_budget hK (psd_budget hP 1 ?_)
  unfold trR
  rw[trace_pt,hX.2]
  norm_num

theorem type_output_mass (w:Weights m)(L:DistillMap m N K)(hL:PPTMap L)
    (hK:0<K)(t:CT m N):
    pairing (phi K) (L (typeCompress t (wordTensor w.state N)))≤
      typeMass t (wordTensor w.state N):=by
  have hX:=hL.1.apply_psd (typeCompress_psd t (wordTensor_psd (state_density w).1 N))
  have h:=psd_pairing (phi_effect hK).2 hX
  rw[pairing_sub_left,pairing_one_left] at h
  have he:trR (L (typeCompress t (wordTensor w.state N)))=
      typeMass t (wordTensor w.state N):=by
    unfold trR typeMass;rw[hL.2.1];rfl
  rw[he] at h
  linarith

theorem type_output_budget (c:Root w)(L:DistillMap m N K)(hL:PPTMap L)
    (hK:0<K)(t:CT m N):
    pairing (phi K) (L (typeCompress t (wordTensor w.state N)))≤
      Real.exp (c.typeScore t)/(K:ℝ):=
  overlap_budget hK (hL.budget (c.type_budget t))

theorem distill_pinching (w:Weights m)(L:DistillMap m N K)(hL:PPTMap L):
    distillFidelity w L≤(counterDimension m N:ℝ)*
      ∑t:CT m N,pairing (phi K) (L (typeCompress t (wordTensor w.state N))):=by
  have h:=hL.1.apply_psd (typePinch_order (wordTensor_psd (state_density w).1 N))
  have h':=psd_pairing (phi_psd K) h
  rw[map_sub,map_smul,map_sum,pairing_sub_right,←Complex.ofReal_natCast,pairing_smul_right,
    pairing_sum_right',counterDimension_eq] at h'
  unfold distillFidelity
  linarith

theorem state_fidelity_upper (c:Root w)(hw:w.entangled)(L:DistillMap m N K)(hL:PPTMap L)
    (hK:0<K){η:ℝ}(hη:0<η)(hRate:Real.exp ((N:ℝ)*(c.rate+η))≤(K:ℝ)):
    let δ:=η/(2*(1+∑i:Fin m,(c.logA i+c.logB i)))
    let h:=min (δ/2) (1/2)
    distillFidelity w L≤
      (counterDimension m N:ℝ)^2*Real.exp (-(N:ℝ)*η/2)+
      4*(m:ℝ)*(counterDimension m N:ℝ)*Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let δ:=η/(2*(1+∑i:Fin m,(c.logA i+c.logB i)))
  let h:=min (δ/2) (1/2)
  have hc:0≤∑i:Fin m,(c.logA i+c.logB i):=sum_nonneg fun i _=>
    add_nonneg (c.logA_nonneg i) (c.logB_nonneg i)
  have hδ:0<δ:=div_pos hη (by linarith)
  have hprod:δ*(∑i:Fin m,(c.logA i+c.logB i))≤η/2:=by
    have he:δ*(2*(1+∑i:Fin m,(c.logA i+c.logB i)))=η:=div_mul_cancel₀ _ (by linarith)
    nlinarith
  have ha:=w.a_pos hw
  have ht (t:CT m N)(ht:iidNear w.q w.a w.beta δ t):
      pairing (phi K) (L (typeCompress t (wordTensor w.state N)))≤Real.exp (-(N:ℝ)*η/2):=by
    apply (type_output_budget c L hL hK t).trans
    have h1:=c.typeScore_typical ha ht
    apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).2
    calc
      _≤Real.exp ((N:ℝ)*(c.rate+η/2)):=Real.exp_le_exp.mpr
        (h1.trans (by gcongr))
      _=Real.exp (-(N:ℝ)*η/2)*Real.exp ((N:ℝ)*(c.rate+η)):=by
        rw[←Real.exp_add];congr 1;ring
      _≤_:=mul_le_mul_of_nonneg_left hRate (Real.exp_pos _).le
  have hterm (t:CT m N):
      pairing (phi K) (L (typeCompress t (wordTensor w.state N)))≤
        Real.exp (-(N:ℝ)*η/2)+
        (if ¬iidNear w.q w.a w.beta δ t then typeMass t (wordTensor w.state N) else 0):=by
    by_cases hnear:iidNear w.q w.a w.beta δ t
    · simpa[hnear,neg_mul] using ht t hnear
    · simp[hnear]
      have hpos:=Real.exp_pos (-((N:ℝ)*η)/2)
      linarith[type_output_mass w L hL hK t]
  have hs:=sum_le_sum (fun t (_:t∈(univ:Finset (CT m N)))=>hterm t)
  rw[sum_add_distrib,←sum_filter,sum_const,card_univ,nsmul_eq_mul,counterDimension_eq] at hs
  have hmass:=iid_atypical_mass (N:=N) (w.q_prob ha) ha.le w.beta_nonneg w.a_beta_total hδ
  rw[←state_as_pair w ha] at hmass
  apply (distill_pinching w L hL).trans
  have hsum:=hs.trans (add_le_add le_rfl hmass)
  have hmul:=mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (counterDimension m N))
  unfold h δ at *
  convert hmul using 1 <;> ring

theorem state_fidelity_upper_separable (w:Weights m)(hw:¬w.entangled)
    (L:DistillMap m N K)(hL:PPTMap L)(hK:0<K):distillFidelity w L≤1/(K:ℝ):=by
  have hX: density (wordTensor w.state N):=wordTensor_density (state_density w) N
  have hP:(pt (wordTensor w.state N)).PosSemidef:=by
    rw[wordTensor_pt]
    exact wordTensor_psd (state_PPT_of_no_active w hw) N
  have hPT:(pt (L (wordTensor w.state N))).PosSemidef:=by
    have h:=hL.2.2.apply_psd hP
    rw[ptConj_apply,pt_pt] at h
    exact h
  exact overlap_PPT hK (hL.density hX) hPT

def stateConverseTail (c:Root w)(η:ℝ)(N:ℕ):ℝ:=
  let δ:=η/(2*(1+∑i:Fin m,(c.logA i+c.logB i)))
  let h:=min (δ/2) (1/2)
  (counterDimension m N:ℝ)^2*Real.exp (-(N:ℝ)*η/2)+
  4*(m:ℝ)*(counterDimension m N:ℝ)*Real.exp (-h*δ*(N:ℝ)/2)

theorem stateConverseTail_limit (c:Root w){η:ℝ}(hη:0<η):
    Tendsto (stateConverseTail c η) atTop (𝓝 0):=by
  let δ:=η/(2*(1+∑i:Fin m,(c.logA i+c.logB i)))
  let h:=min (δ/2) (1/2)
  have hc:0≤∑i:Fin m,(c.logA i+c.logB i):=sum_nonneg fun i _=>
    add_nonneg (c.logA_nonneg i) (c.logB_nonneg i)
  have hδ:0<δ:=div_pos hη (by linarith)
  have hh:0<h:=lt_min (by linarith) (by norm_num)
  have h1:=polynomial_exp_limit (4*m) (a:=η/2) (by positivity)
  have h2:0<h*δ/2:=by positivity
  have h3:=(polynomial_exp_limit (2*m) h2).const_mul (4*(m:ℝ))
  have h4:=h1.add h3
  simp only[mul_zero,add_zero] at h4
  convert h4 using 1
  funext N
  unfold stateConverseTail counterDimension
  simp only[Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw[←pow_mul,show 2*m*2=4*m by omega]
  change ((N:ℝ)+1)^(4*m)*Real.exp (-(N:ℝ)*η/2)+
    4*(m:ℝ)*((N:ℝ)+1)^(2*m)*Real.exp (-h*δ*(N:ℝ)/2)=
    ((N:ℝ)+1)^(4*m)*Real.exp (-(η/2)*(N:ℝ))+
      4*(m:ℝ)*(((N:ℝ)+1)^(2*m)*Real.exp (-(h*δ/2)*(N:ℝ)))
  rw[show -(N:ℝ)*η/2=-(η/2)*(N:ℝ) by ring,
    show -h*δ*(N:ℝ)/2=-(h*δ/2)*(N:ℝ) by ring]
  ring

#print axioms state_fidelity_upper
#print axioms state_fidelity_upper_separable
#print axioms stateConverseTail_limit
end
end Cross
end General
end PlatypusPPT
