module
public import ProfileAchieve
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
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m:ℕ}{q:Coeff m}

/-- Operational adaptive entanglement-generation rate in natural logarithmic
units per channel use. Arbitrary finite memories, arbitrary CP and TP
maps whose Bob-transpose conjugates are CP, and genuine transmitted
physical channel subsystems are quantified by Protocol. -/
def AchievableRate (q:Coeff m) (R:ℝ):Prop:=
    ∀ε:ℝ,0<ε→∃N0:ℕ,∀N≥N0,∃K:ℕ,0<K∧
      Real.exp ((N:ℝ)*(R-ε))≤(K:ℝ)∧
      ∃p:Protocol m (finWire K) (finWire K) N,
        1-ε≤pairing (phi K) (run (actual q) p)

def converseTail (c:RateRoot q) (η:ℝ) (N:ℕ):ℝ:=
    let δ:=η/(2*(1+∑i:Fin m,c.logWeight i))
    let h:=min (δ/2) (1/2)
    (counterDimension m N:ℝ)^2*Real.exp (-(N:ℝ)*η/2)+
      2*(m:ℝ)*(counterDimension m N:ℝ)*Real.exp (-h*δ*(N:ℝ)/2)

theorem polynomial_exp_limit (k:ℕ) {a:ℝ} (ha:0<a):
    Tendsto (fun N:ℕ=>((N:ℝ)+1)^k*Real.exp (-a*(N:ℝ))) atTop (𝓝 0):=by
  have ht:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha
  have hc:Tendsto (fun N:ℕ=>(N:ℝ)+1) atTop atTop :=by
    rw[Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨n,hn⟩:=exists_nat_ge b
    refine ⟨n,?_⟩
    intro N hN
    have hn':(n:ℝ)≤(N:ℝ):=by exact_mod_cast hN
    linarith[hn.trans hn']
  have h' := (ht.comp hc).const_mul (Real.exp a)
  rw[mul_zero] at h'
  convert h' using 1
  funext N
  simp only[Function.comp_apply,Real.rpow_natCast]
  rw[mul_left_comm,←Real.exp_add]
  congr 1
  ring

theorem converseTail_limit (hp:∀i,0<q i) (c:RateRoot q) {η:ℝ} (hη:0<η):
    Tendsto (converseTail c η) atTop (𝓝 0):=by
  let δ:=η/(2*(1+∑i:Fin m,c.logWeight i))
  let h:=min (δ/2) (1/2)
  have hc:0≤∑i:Fin m,c.logWeight i:=sum_nonneg fun i _=>c.logWeight_nonneg hp i
  have hδ:0<δ:=div_pos hη (by linarith)
  have hh:0<h:=lt_min (by linarith) (by norm_num)
  have h1:=polynomial_exp_limit (4*m) (a:=η/2) (by positivity)
  have h2:0<h*δ/2:=by positivity
  have h3:=(polynomial_exp_limit (2*m) h2).const_mul (2*(m:ℝ))
  have h4:=h1.add h3
  simp only[mul_zero,add_zero] at h4
  convert h4 using 1
  funext N
  unfold converseTail counterDimension
  simp only[Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw[←pow_mul,show 2*m*2=4*m by omega]
  change ((N:ℝ)+1)^(4*m)*Real.exp (-(N:ℝ)*η/2)+
    2*(m:ℝ)*((N:ℝ)+1)^(2*m)*Real.exp (-h*δ*(N:ℝ)/2)=
    ((N:ℝ)+1)^(4*m)*Real.exp (-(η/2)*(N:ℝ))+
      2*(m:ℝ)*(((N:ℝ)+1)^(2*m)*Real.exp (-(h*δ/2)*(N:ℝ)))
  rw[show -(N:ℝ)*η/2=-(η/2)*(N:ℝ) by ring,
    show -h*δ*(N:ℝ)/2=-(h*δ/2)*(N:ℝ) by ring]
  ring

theorem exp_error_limit (m:ℕ) {δ:ℝ} (hδ:0<δ):
    Tendsto (fun N:ℕ=>4*(m:ℝ)*Real.exp (-(min (δ/2) (1/2))*δ*(N:ℝ)/2)) atTop (𝓝 0):=by
  have he:0<min (δ/2) (1/2)*δ/2:=by positivity
  have h:=(polynomial_exp_limit 0 he).const_mul (4*(m:ℝ))
  simp only[mul_zero] at h
  convert h using 1
  funext N
  simp only[pow_zero,one_mul]
  congr 1;congr 1;ring

theorem profile_rate_achievable (hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (c:RateRoot q) {R:ℝ} (hR:R≤c.rate):AchievableRate q R:=by
  intro ε hε
  let η:=min (ε/4) (c.rate/4)
  have hη:0<η:=lt_min (by linarith) (by linarith[c.rate_pos])
  have hgap:0<c.rate-η:=by have h:=min_le_right (ε/4) (c.rate/4);unfold η;linarith[c.rate_pos]
  have hdiff:0<c.rate-η-(R-ε):=by have h:=min_le_left (ε/4) (c.rate/4);unfold η;linarith
  obtain ⟨δ,hδ,N1,hN1⟩:=profile_fidelity_lower hq hp hm c hη
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((exp_error_limit m hδ).eventually_lt_const hε)
  obtain ⟨N3,hN3⟩:=exists_nat_gt (Real.log 3/(c.rate-η))
  obtain ⟨N4,hN4⟩:=exists_nat_gt (Real.log 2/(c.rate-η-(R-ε)))
  refine ⟨max (max N1 N2) (max N3 N4),?_⟩
  intro N hN
  have h1:N1≤N:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2:N2≤N:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h3:N3≤N:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h4:N4≤N:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  let x:=Real.exp ((N:ℝ)*(c.rate-η))
  let K:=⌊x⌋₊
  have hx:0<x:=Real.exp_pos _
  have h3R:(N3:ℝ)≤N:=by exact_mod_cast h3
  have h4R:(N4:ℝ)≤N:=by exact_mod_cast h4
  have hX3:3<x:=by
    unfold x
    rw[←Real.exp_log (by norm_num : (0:ℝ)<3)]
    apply Real.exp_lt_exp.mpr
    exact (div_lt_iff₀ hgap).1 (hN3.trans_le h3R)
  have hk1:1<K:=by
    have he:3≤K:=Nat.le_floor (by exact hX3.le)
    omega
  have hk:0<K:=by omega
  have hKx:(K:ℝ)≤x:=Nat.floor_le hx.le
  have hKhalf:x/2≤(K:ℝ):=by
    have he:=Nat.lt_floor_add_one x
    change x<(K:ℝ)+1 at he
    linarith
  have hGap:Real.log 2<(N:ℝ)*(c.rate-η-(R-ε)):=(div_lt_iff₀ hdiff).1 (hN4.trans_le h4R)
  have hRate:Real.exp ((N:ℝ)*(R-ε))≤x/2:=by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    unfold x
    rw[←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨p,hP⟩:=hN1 N h1 K hk1 hKx
  refine ⟨K,hk,hRate.trans hKhalf,p,?_⟩
  have hE:=hN2 N h2
  linarith

theorem profile_rate_excludes (hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (c:RateRoot q) {R:ℝ} (hR:c.rate<R):¬AchievableRate q R:=by
  intro h
  let ε:=min ((R-c.rate)/3) (1/4)
  have hε:0<ε:=lt_min (by linarith) (by norm_num)
  have hε1:ε≤1/4:=min_le_right _ _
  have hε2:ε≤(R-c.rate)/3:=min_le_left _ _
  obtain ⟨N1,hN1⟩:=h ε hε
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((converseTail_limit hp c hε).eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  let N:=max N1 N2
  obtain ⟨K,hK,hRate,p,hP⟩:=hN1 N (le_max_left _ _)
  have hRate':Real.exp ((N:ℝ)*(c.rate+ε))≤(K:ℝ):=by
    apply le_trans _ hRate
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  have hupper:=profile_fidelity_upper hq hp hm c hK p hε hRate'
  change pairing (phi K) (run (actual q) p)≤converseTail c ε N at hupper
  have htail:=hN2 N (le_max_right _ _)
  linarith

/-- Literal complete operational rate formula for every strictly positive
finite profile. The rate in bits is c.rate / log 2. The separate support
compression theorem extends this exact endpoint to zero entries. -/
theorem profile_capacity_positive (hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (c:RateRoot q) (R:ℝ):AchievableRate q R↔R≤c.rate:=by
  refine ⟨?_,profile_rate_achievable hq hp hm c⟩
  intro h
  by_contra! hR
  exact profile_rate_excludes hq hp hm c hR h

#print axioms profile_rate_achievable
#print axioms profile_rate_excludes
#print axioms profile_capacity_positive
#print axioms converseTail_limit
end
end General
end PlatypusPPT
