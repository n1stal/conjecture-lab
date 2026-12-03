module
public import CrossCostAsymptotic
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
variable {m N K:ℕ}

theorem cost_zero_of_no_active (w:Weights m)(hw:¬w.entangled):w.cost=0:=by
  unfold Weights.cost
  apply sum_eq_zero
  intro i _
  by_cases ha:w.alpha i=0
  · rw[ha,zero_add,chooseExp_self]
  · have hb:w.beta i=0:=by
      by_contra! h
      exact hw ⟨i,lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm ha),
        lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm h)⟩
    rw[hb,chooseExp_zero]

theorem cost_nonneg (w:Weights m):0≤w.cost:=by
  by_cases hw:w.entangled
  · let c:=Classical.choice (root_exists w hw)
    exact c.rate_nonneg.trans c.rate_le_cost
  · rw[cost_zero_of_no_active w hw]

def eqProj (K:ℕ):Op (Target K):=
  diagonal (fun p=>if p.1=p.2 then 1 else 0)

def classicalPhi (K:ℕ):Op (Target K):=(1/(K:ℂ)) • eqProj K

theorem eqProj_psd (K:ℕ):(eqProj K).PosSemidef:=by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro p;split_ifs <;> simp

theorem eqProj_idem (K:ℕ):eqProj K*eqProj K=eqProj K:=by
  ext p q
  simp only[eqProj,Matrix.diagonal_mul,Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem eqProj_trace (K:ℕ):(eqProj K).trace=(K:ℂ):=by
  rw[eqProj,Matrix.trace_diagonal,Fintype.sum_prod_type]
  simp[eq_comm]

theorem eqProj_pt (K:ℕ):pt (eqProj K)=eqProj K:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only[pt_apply,eqProj,Matrix.diagonal_apply,Prod.mk.injEq]
  by_cases ha:a=c <;> by_cases hb:b=d <;> simp_all[eq_comm]

theorem classicalPhi_density (hK:0<K):density (classicalPhi K):=by
  refine ⟨?_,?_⟩
  · unfold classicalPhi
    rw[←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div]
    exact psd_smul_real (eqProj_psd K) (div_nonneg zero_le_one (Nat.cast_nonneg K))
  · rw[classicalPhi,Matrix.trace_smul,eqProj_trace,smul_eq_mul]
    exact div_mul_cancel₀ _ (by exact_mod_cast hK.ne')

theorem classicalPhi_pt_psd (hK:0<K):(pt (classicalPhi K)).PosSemidef:=by
  rw[classicalPhi,pt_smul,eqProj_pt]
  exact (classicalPhi_density hK).1

theorem eqProj_mul_phi (K:ℕ):eqProj K*phi K=phi K:=by
  ext p q
  simp only[eqProj,phi,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,proj_outer,outer_apply,eqKet]
  split_ifs <;> simp_all

theorem phi_mul_eqProj (K:ℕ):phi K*eqProj K=phi K:=by
  have h:=congrArg Matrix.conjTranspose (eqProj_mul_phi K)
  simpa only[Matrix.conjTranspose_mul,(phi_psd K).isHermitian.eq,(eqProj_psd K).isHermitian.eq] using h

theorem phi_classical_domination (hK:0<K):
    (((K:ℝ):ℂ) • classicalPhi K-phi K).PosSemidef:=by
  have he:((K:ℝ):ℂ) • classicalPhi K=eqProj K:=by
    rw[classicalPhi,smul_smul]
    have hc:(K:ℂ)≠0:=by exact_mod_cast hK.ne'
    have hh:(K:ℂ) * (1/(K:ℂ))=1:=by field_simp [hc]
    rw[Complex.ofReal_natCast,hh,one_smul]
  rw[he]
  have hh:(eqProj K-phi K).IsHermitian:=by
    exact (eqProj_psd K).isHermitian.sub (phi_psd K).isHermitian
  have hi:(eqProj K-phi K)*(eqProj K-phi K)=eqProj K-phi K:=by
    rw[Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,eqProj_idem,eqProj_mul_phi,phi_mul_eqProj,phi_idem hK]
    abel
  have h:=Matrix.posSemidef_conjTranspose_mul_self (eqProj K-phi K)
  rw[hh.eq,hi] at h
  exact h

theorem PPTMap_preserves_PPT {A B C D:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
    [Fintype C][DecidableEq C][Fintype D][DecidableEq D]
    {L:QMap (A×B) (C×D)}(hL:PPTMap L){X:Op (A×B)}(hp:(pt X).PosSemidef):
    (pt (L X)).PosSemidef:=by
  have h:=hL.2.2.apply_psd hp
  rwa[ptConj_apply,pt_pt] at h

abbrev DilutionMap (m N K:ℕ):Type:=QMap (Target K) (WordPair m N)

/-- Variational operational trace-distance predicate: every actual
two-outcome quantum effect distinguishes these states by at most ε.
For density matrices this is the trace distance, without selecting an
eigenbasis as part of the definition. -/
def TestClose {I:Type}[Fintype I][DecidableEq I](ε:ℝ)(X Y:Op I):Prop:=
  ∀E:Op I,effect E→|pairing E X-pairing E Y|≤ε

def CostAchievable (w:Weights m)(R:ℝ):Prop:=
  ∀ε:ℝ,0<ε→∃N0:ℕ,∀N≥N0,∃K:ℕ,0<K∧
    (K:ℝ)≤Real.exp ((N:ℝ)*(R+ε))∧
    ∃L:DilutionMap m N K,PPTMap L∧TestClose ε (L (phi K)) (wordTensor w.state N)

theorem good_cost_effect (w:Weights m){δ:ℝ}(hδ:0<δ):
    let S:Finset (CT m N):=univ.filter (iidNear w.q w.a w.beta δ)
    let E:=∑t∈S,normalizedTypeEffect (ones m) t
    effect E∧
      pairing E (wordTensor w.state N)≥1-4*(m:ℝ)*Real.exp (-(min (δ/2) (1/2))*δ*(N:ℝ)/2):=by
  classical
  let S:Finset (CT m N):=univ.filter (iidNear w.q w.a w.beta δ)
  let E:=∑t∈S,normalizedTypeEffect (ones m) t
  have hQ (t:CT m N):=(normType_psd (ones m) (ones_nonneg m) (ones_le_one m) t)
  have hcomp:=typeProj_subset_complement S
  have hsmall:=Matrix.posSemidef_sum S (fun t _=>(hQ t).2)
  have he:(1-E)=(1-∑t∈S,typeProj t)+∑t∈S,(typeProj t-normalizedTypeEffect (ones m) t):=by
    unfold E;rw[sum_sub_distrib];abel
  refine ⟨⟨Matrix.posSemidef_sum S (fun t _=>(hQ t).1),he ▸ (hcomp.add hsmall)⟩,?_⟩
  rw[state_as_pair_all w,pairing_finset_left]
  simp_rw[normType_pair (ones m) (ones_nonneg m) (ones_le_one m)
    w.q_prob_all w.a_nonneg w.beta_nonneg w.a_beta_total]
  have hmass:=iid_atypical_mass (N:=N) w.q_prob_all w.a_nonneg w.beta_nonneg w.a_beta_total hδ
  have htotal:=typeMass_sum (wordTensor (pairState w.q w.a w.beta) N)
  rw[trR_density (wordTensor_density (pairState_density w.q_prob_all w.a_nonneg w.beta_nonneg w.a_beta_total) N)] at htotal
  have hsplit:∑t∈S,typeMass t (wordTensor (pairState w.q w.a w.beta) N)+
      (∑t∈univ.filter (fun t:CT m N=>¬iidNear w.q w.a w.beta δ t),
        typeMass t (wordTensor (pairState w.q w.a w.beta) N))=1:=by
    unfold S;rw[sum_filter_add_sum_filter_not,htotal]
  linarith

theorem good_cost_PPT_overlap (w:Weights m){δ a:ℝ}
    (hS:∀t:CT m N,iidNear w.q w.a w.beta δ t→a≤typeRowValue (ones m) t)
    (ha:0<a){σ:Op (WordPair m N)}(hσ:density σ)(hP:(pt σ).PosSemidef):
    pairing (∑t∈univ.filter (iidNear w.q w.a w.beta δ),normalizedTypeEffect (ones m) t) σ≤
        (counterDimension m N:ℝ)/a:=by
  rw[pairing_finset_left]
  calc
    _≤∑t∈univ.filter (iidNear w.q w.a w.beta δ),1/a:=
      sum_le_sum fun t ht=>(type_cost_overlap t hσ hP).trans
        (one_div_le_one_div_of_le ha (hS t (mem_filter.mp ht).2))
    _≤∑t:CT m N,1/a:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
    _=_:=by rw[sum_const,card_univ,nsmul_eq_mul,counterDimension_eq];ring

theorem cost_protocol_bound (w:Weights m)(L:DilutionMap m N K)(hL:PPTMap L)(hK:0<K)
    {δ a:ℝ}(ha:0<a)
    (hS:∀t:CT m N,iidNear w.q w.a w.beta δ t→a≤typeRowValue (ones m) t):
    pairing (∑t∈univ.filter (iidNear w.q w.a w.beta δ),normalizedTypeEffect (ones m) t) (L (phi K))≤
        (K:ℝ)*(counterDimension m N:ℝ)/a:=by
  let E:Op (WordPair m N):=∑t∈(univ:Finset (CT m N)).filter (iidNear w.q w.a w.beta δ),normalizedTypeEffect (ones m) t
  have hE:E.PosSemidef:=Matrix.posSemidef_sum _ (fun t _=>(normType_psd (ones m) (ones_nonneg m) (ones_le_one m) t).1)
  have h:=hL.1.apply_psd (phi_classical_domination hK)
  rw[map_sub,map_smul] at h
  have hpair:=psd_pairing hE h
  rw[pairing_sub_right,pairing_smul_right] at hpair
  have hu:=good_cost_PPT_overlap w hS ha (hL.density (classicalPhi_density hK))
    (PPTMap_preserves_PPT hL (classicalPhi_pt_psd hK))
  have hu':(K:ℝ)*pairing E (L (classicalPhi K))≤(K:ℝ)*((counterDimension m N:ℝ)/a):=
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)
  change pairing E (L (phi K))≤_
  calc
    _≤(K:ℝ)*pairing E (L (classicalPhi K)):=sub_nonneg.mp hpair
    _≤_:=hu'
    _=_:=by ring

/-- Strong converse below the exact weighted-binary-entropy cost.
One explicit test of the actual output distinguishes it from the
target with probability difference approaching one, uniformly over
all PPT-preserving CPTP maps. -/
theorem cross_cost_strong_converse (w:Weights m){η ε:ℝ}(hη:0<η)(hε:0<ε):
    ∃N0:ℕ,∀N≥N0,∀K:ℕ,0<K→
      (K:ℝ)≤Real.exp ((N:ℝ)*(w.cost-η))→
      ∀L:DilutionMap m N K,PPTMap L→
      ∃E:Op (WordPair m N),effect E∧
        1-ε≤pairing E (wordTensor w.state N)-pairing E (L (phi K)):=by
  classical
  by_cases hw:w.entangled
  · have ha:=w.a_pos hw
    obtain ⟨δ,hδ,N1,hN1⟩:=good_cost_rate w (show 0<η/2 by positivity)
    have ht1:=exp_error_limit m hδ
    have ht2:=polynomial_exp_limit (2*m) (a:=η/2) (by positivity)
    obtain ⟨N2,hN2⟩:=eventually_atTop.mp (ht1.eventually_lt_const (show 0<ε/2 by positivity))
    obtain ⟨N3,hN3⟩:=eventually_atTop.mp (ht2.eventually_lt_const (show 0<ε/2 by positivity))
    refine ⟨max N1 (max N2 N3),?_⟩
    intro N hN K hK hR L hL
    have h1:N1≤N:=(le_max_left _ _).trans hN
    have h2:N2≤N:=((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have h3:N3≤N:=((le_max_right _ _).trans (le_max_right _ _)).trans hN
    let E:Op (WordPair m N):=∑t∈(univ:Finset (CT m N)).filter (iidNear w.q w.a w.beta δ),normalizedTypeEffect (ones m) t
    have hE:=good_cost_effect (N:=N) w hδ
    have hS (t:CT m N)(ht:iidNear w.q w.a w.beta δ t):
        Real.exp ((N:ℝ)*(w.cost-η/2))≤typeRowValue (ones m) t:=(hN1 N h1 t ht).1
    have hu:=cost_protocol_bound w L hL hK (Real.exp_pos ((N:ℝ)*(w.cost-η/2))) hS
    have hb:pairing E (L (phi K))≤((N:ℝ)+1)^(2*m)*Real.exp (-(η/2)*(N:ℝ)):=by
      apply hu.trans
      have h:=mul_le_mul_of_nonneg_right hR (show 0≤(counterDimension m N:ℝ) by positivity)
      apply le_trans (div_le_div_of_nonneg_right h (Real.exp_pos _).le)
      unfold counterDimension
      simp only[Nat.cast_pow,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,←Real.exp_neg]
      rw[mul_comm (Real.exp _) (((N:ℝ)+1)^(2*m)),mul_assoc,←Real.exp_add]
      ring_nf
      exact le_rfl
    refine ⟨E,hE.1,?_⟩
    have hlow:=hE.2
    change pairing E (wordTensor w.state N)≥_ at hlow
    linarith[hN2 N h2,hN3 N h3]
  · refine ⟨1,?_⟩
    intro N hN K hK hR L hL
    rw[cost_zero_of_no_active w hw,zero_sub] at hR
    have hNr:0<(N:ℝ):=Nat.cast_pos.mpr (by omega)
    have he:Real.exp ((N:ℝ)*(-η))<1:=by
      rw[←Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith only[mul_pos hNr hη])
    exact False.elim (not_lt_of_ge (show (1:ℝ)≤K by exact_mod_cast hK) (hR.trans_lt he))

theorem cost_rate_excludes (w:Weights m){R:ℝ}(hR:R<w.cost):¬CostAchievable w R:=by
  intro h
  let ε:=min ((w.cost-R)/3) (1/4)
  have hε:0<ε:=lt_min (by linarith) (by norm_num)
  have he:ε≤(w.cost-R)/3:=min_le_left _ _
  have hε1:ε≤1/4:=min_le_right _ _
  obtain ⟨N1,hN1⟩:=h ε hε
  obtain ⟨N2,hN2⟩:=cross_cost_strong_converse w hε (by norm_num:0<(1/4:ℝ))
  let N:=max N1 N2
  obtain ⟨K,hK,hRate,L,hL,hclose⟩:=hN1 N (le_max_left _ _)
  have hRate':(K:ℝ)≤Real.exp ((N:ℝ)*(w.cost-ε)):=hRate.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)))
  obtain ⟨E,hE,hsep⟩:=hN2 N (le_max_right _ _) K hK hRate' L hL
  have hc:=hclose E hE
  rw[abs_le] at hc
  linarith

#print axioms cross_cost_strong_converse
#print axioms cost_rate_excludes
end
end Cross
end General
end PlatypusPPT
