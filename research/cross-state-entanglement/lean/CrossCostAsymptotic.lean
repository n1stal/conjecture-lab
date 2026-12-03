module
public import CrossCostWitness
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
variable {m N:ℕ}

/-- Upper binomial entropy bound, complementary to the already
verified lower bound in ProfileEntropy. -/
theorem log_choose_upper (n k:ℕ)(hk:k≤n):
    Real.log (n.choose k:ℝ)≤chooseExp (n:ℝ) (k:ℝ):=by
  by_cases h0:k=0
  · simp[h0]
  by_cases h1:k=n
  · subst k;simp
  have hkn:k<n:=lt_of_le_of_ne hk h1
  have hkpos:0<k:=Nat.pos_of_ne_zero h0
  have hnpos:0<n:=hkpos.trans hkn
  have hknpos:0<n-k:=Nat.sub_pos_of_lt hkn
  have hs:(n:ℝ)^n=∑j∈range (n+1),weightedChoose n k j:=by
    have he:(n:ℝ)=(k:ℝ)+((n-k:ℕ):ℝ):=by rw[Nat.cast_sub hk];ring
    rw[he,add_pow]
    apply sum_congr rfl
    intro j _;unfold weightedChoose;ring
  have hm:weightedChoose n k k≤(n:ℝ)^n:=by
    rw[hs]
    exact single_le_sum (f:=weightedChoose n k)
      (fun j _=>weightedChoose_nonneg n k j) (mem_range.mpr (by omega))
  have hc:0<(n.choose k:ℝ):=Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hkpos
  have hlR:0<((n-k:ℕ):ℝ):=Nat.cast_pos.mpr hknpos
  have hA:0<weightedChoose n k k:=by unfold weightedChoose;positivity
  have hlog:=Real.log_le_log hA hm
  unfold weightedChoose at hlog
  rw[Real.log_pow,Real.log_mul (mul_ne_zero hc.ne' (pow_ne_zero _ hkR.ne')) (pow_ne_zero _ hlR.ne'),
    Real.log_mul hc.ne' (pow_ne_zero _ hkR.ne'),Real.log_pow,Real.log_pow] at hlog
  unfold chooseExp xlog
  rw[Nat.cast_sub hk] at hlog
  linarith

def costTerm (p:ℝ×ℝ):ℝ:=chooseExp (p.1+p.2) p.1

theorem costTerm_continuous:Continuous costTerm:=by
  unfold costTerm
  exact chooseExp_continuous.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)

theorem costTerm_radius (w:Weights m)(hm:0<m){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∀i:Fin m,∀p:ℝ×ℝ,
      |p.1-w.beta i|≤δ→|p.2-w.alpha i|≤δ→
      |costTerm p-costTerm (w.beta i,w.alpha i)|≤η/(2*((m:ℝ)+1)):=by
  let ε:=η/(2*((m:ℝ)+1))
  have hε:0<ε:=by positivity
  have h (i:Fin m):∃d:ℝ,0<d∧∀p:ℝ×ℝ,
      dist p (w.beta i,w.alpha i)<d→
      dist (costTerm p) (costTerm (w.beta i,w.alpha i))<ε:=
    Metric.continuousAt_iff.mp costTerm_continuous.continuousAt ε hε
  choose d hd hclose using h
  letI : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  obtain ⟨δ,hδ,hδi⟩:=commonRadius d hd
  refine ⟨δ/2,by positivity,?_⟩
  intro i p h1 h2
  have hdist:dist p (w.beta i,w.alpha i)<d i:=by
    rw[Prod.dist_eq,max_lt_iff]
    simp only[Real.dist_eq]
    exact ⟨lt_of_le_of_lt h1 (by linarith[hδi i]),lt_of_le_of_lt h2 (by linarith[hδi i])⟩
  simpa only[Real.dist_eq] using (hclose i p hdist).le

theorem typeCost_log_bounds (t:CT m N):
    let C:=∑i:Fin m,costTerm (((t.1 i).val:ℝ),((t.2 i).val:ℝ))
    C-2*(m:ℝ)*Real.log ((N:ℝ)+1)≤Real.log (typeRowValue (ones m) t)∧
      Real.log (typeRowValue (ones m) t)≤C:=by
  let U (i:Fin m):ℝ:=(((t.1 i).val+(t.2 i).val).choose (t.1 i).val:ℝ)
  have hU (i:Fin m):0<U i:=Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum:Real.log (typeRowValue (ones m) t)=∑i:Fin m,Real.log (U i):=by
    rw[cost_row_count]
    exact Real.log_prod (fun i _=>(hU i).ne')
  have hlocal (i:Fin m):
      costTerm (((t.1 i).val:ℝ),((t.2 i).val:ℝ))-2*Real.log ((N:ℝ)+1)≤Real.log (U i)∧
      Real.log (U i)≤costTerm (((t.1 i).val:ℝ),((t.2 i).val:ℝ)):=by
    have h1:=log_choose_lower ((t.1 i).val+(t.2 i).val) (t.1 i).val (by omega)
    have h2:=log_choose_upper ((t.1 i).val+(t.2 i).val) (t.1 i).val (by omega)
    have hk:((t.1 i).val:ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.le_of_lt_succ (t.1 i).isLt)
    have hl:((t.2 i).val:ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.le_of_lt_succ (t.2 i).isLt)
    have he:((t.1 i).val:ℝ)+((t.2 i).val:ℝ)+1≤((N:ℝ)+1)^2:=by
      nlinarith only[hk,hl,sq_nonneg (N:ℝ)]
    have hL:=Real.log_le_log (by positivity : 0<((t.1 i).val:ℝ)+((t.2 i).val:ℝ)+1) he
    rw[Real.log_pow] at hL
    norm_num at hL
    simp only[Nat.cast_add] at h1 h2
    unfold U costTerm
    exact ⟨by linarith,h2⟩
  rw[hsum]
  constructor
  · have h:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin m)))=>(hlocal i).1)
    rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith
  · exact sum_le_sum (fun i _=>(hlocal i).2)

/-- Both directions needed to bound support dimensions for actual
dilution, not just the distillation row witness. -/
theorem good_cost_rate (w:Weights m){η:ℝ}(hη:0<η):
    ∃δ:ℝ,0<δ∧∃N0:ℕ,∀N≥N0,∀t:CT m N,
      iidNear w.q w.a w.beta δ t→
      Real.exp ((N:ℝ)*(w.cost-η))≤typeRowValue (ones m) t∧
      typeRowValue (ones m) t≤Real.exp ((N:ℝ)*(w.cost+η)):=by
  have hm:0<m:=w.m_pos
  obtain ⟨δ,hδ,hcont⟩:=costTerm_radius w hm hη
  obtain ⟨N0,hN0⟩:=choose_log_penalty m hη
  refine ⟨δ,hδ,N0,?_⟩
  intro N hN t ht
  obtain ⟨hNp,hpen⟩:=hN0 N hN
  have hnr:0<(N:ℝ):=Nat.cast_pos.mpr hNp
  let d (i:Fin m):ℝ:=costTerm (((t.1 i).val:ℝ)/(N:ℝ),((t.2 i).val:ℝ)/(N:ℝ))
  have hloc (i:Fin m):|d i-costTerm (w.beta i,w.alpha i)|≤η/(2*((m:ℝ)+1)):=by
    obtain ⟨h1,h2⟩:=near_counts_all hNp ht i
    exact hcont i _ h1 h2
  have hC:∑i:Fin m,costTerm (w.beta i,w.alpha i)=w.cost:=by
    unfold Weights.cost
    apply sum_congr rfl;intro i _;unfold costTerm;rw[add_comm]
  have habs:|(∑i:Fin m,d i)-w.cost|≤η/2:=by
    rw[←hC,←sum_sub_distrib]
    calc
      _≤∑i:Fin m,|d i-costTerm (w.beta i,w.alpha i)|:=abs_sum_le_sum_abs _ _
      _≤∑i:Fin m,η/(2*((m:ℝ)+1)):=sum_le_sum (fun i _=>hloc i)
      _≤η/2:=by
        simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw[←mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0<2*((m:ℝ)+1))).2
        nlinarith
  have hscale:∑i:Fin m,costTerm (((t.1 i).val:ℝ),((t.2 i).val:ℝ))=(N:ℝ)*∑i:Fin m,d i:=by
    rw[mul_sum]
    apply sum_congr rfl
    intro i _
    have h1:0≤((t.1 i).val:ℝ)/(N:ℝ):=by positivity
    have h2:((t.1 i).val:ℝ)/(N:ℝ)≤((t.1 i).val:ℝ)/(N:ℝ)+((t.2 i).val:ℝ)/(N:ℝ):=le_add_of_nonneg_right (by positivity)
    have h:=chooseExp_scale hnr h1 h2
    rw[mul_add,mul_div_cancel₀ _ hnr.ne',mul_div_cancel₀ _ hnr.ne'] at h
    exact h
  have hL:=typeCost_log_bounds t
  dsimp only[] at hL
  rw[hscale] at hL
  rw[abs_le] at habs
  have hp:0<typeRowValue (ones m) t:=lt_of_lt_of_le zero_lt_one
    (typeRowValue_ge_one (ones m) (ones_nonneg m) t)
  constructor
  · apply (Real.le_log_iff_exp_le hp).1
    nlinarith only[hL.1,habs.1,hpen, mul_nonneg hnr.le (show 0≤(∑i:Fin m,d i)-w.cost+η/2 by linarith)]
  · apply (Real.log_le_iff_le_exp hp).1
    nlinarith only[hL.2,habs.2,mul_nonneg hnr.le (show 0≤w.cost+η/2-(∑i:Fin m,d i) by linarith),mul_nonneg hnr.le hη.le]

#print axioms log_choose_upper
#print axioms good_cost_rate
end
end Cross
end General
end PlatypusPPT
