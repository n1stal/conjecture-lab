module
public import CrossEntropy
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Kronecker Topology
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

variable {m N:ℕ}

/-- The literal cross-shaped state, for possibly unnormalized
nonnegative orientation weights. These are actual complex projectors. -/
def rawState (alpha beta:Coeff m):Op (Bip m):=pairState alpha 1 beta

def Weights.state (w:Weights m):Op (Bip m):=rawState w.alpha w.beta

theorem rawState_psd (alpha beta:Coeff m):(rawState alpha beta).PosSemidef:=by
  unfold rawState pairState
  exact Matrix.posSemidef_sum _ (fun i _=>ketProj_psd _)

def crossDiagonal (alpha beta:Coeff m):Op (Bip m):=
  ∑i:Fin m,((alpha i:ℂ) • ketProj (firstKet m i)+(beta i:ℂ) • ketProj (secondKet m i))

def crossCoeff (alpha beta:Coeff m):Coeff m:=fun i=>Real.sqrt (alpha i)*Real.sqrt (beta i)

theorem crossDiagonal_psd (alpha beta:Coeff m)(ha:∀i,0≤alpha i)(hb:∀i,0≤beta i):
    (crossDiagonal alpha beta).PosSemidef:=by
  unfold crossDiagonal
  exact Matrix.posSemidef_sum _ (fun i _=>(psd_smul_real (ketProj_psd _) (ha i)).add
    (psd_smul_real (ketProj_psd _) (hb i)))

theorem rawState_expand (alpha beta:Coeff m)(ha:∀i,0≤alpha i)(hb:∀i,0≤beta i):
    rawState alpha beta=crossDiagonal alpha beta+
       ∑i:Fin m,(crossCoeff alpha beta i:ℂ) •
        (outer (firstKet m i) (secondKet m i)+outer (secondKet m i) (firstKet m i)):=by
  unfold rawState pairState crossDiagonal
  rw[←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold pairKet crossCoeff
  simp only[one_mul,proj_outer,outer_add_l,outer_add_r,outer_smul_l,outer_smul_r,
    Complex.conj_ofReal,smul_smul,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i)]
  ext p q
  simp[Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have haC:((Real.sqrt (alpha i):ℝ):ℂ)^2=(alpha i:ℂ):=by exact_mod_cast Real.sq_sqrt (ha i)
  have hbC:((Real.sqrt (beta i):ℝ):ℂ)^2=(beta i:ℂ):=by exact_mod_cast Real.sq_sqrt (hb i)
  ring_nf
  rw[haC,hbC]
  ring

theorem crossDiagonal_pt (alpha beta:Coeff m):pt (crossDiagonal alpha beta)=crossDiagonal alpha beta:=by
  unfold crossDiagonal
  rw[pt_sum]
  apply sum_congr rfl
  intro i _
  rw[pt_add,pt_smul,pt_smul]
  simp [firstKet,secondKet,proj_outer,outer_evec,pt_matrixUnit]

theorem crossDiagonal_trace (alpha beta:Coeff m):
    trR (crossDiagonal alpha beta)=∑i:Fin m,(alpha i+beta i):=by
  unfold crossDiagonal trR
  rw[Matrix.trace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp[Matrix.trace_add,Matrix.trace_smul,proj_outer,trace_outer,firstKet,secondKet,inner_evec,-outer_evec,evec]

theorem rawState_trace (alpha beta:Coeff m)(ha:∀i,0≤alpha i)(hb:∀i,0≤beta i):
    (rawState alpha beta).trace=((∑i:Fin m,(alpha i+beta i):ℝ):ℂ):=by
  rw[rawState_expand alpha beta ha hb,Matrix.trace_add,Matrix.trace_sum,Complex.ofReal_sum]
  unfold crossDiagonal
  rw[Matrix.trace_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp[Matrix.trace_smul,Matrix.trace_add,proj_outer,trace_outer,firstKet,secondKet,inner_evec,
    Complex.ofReal_add,-outer_evec,evec]

theorem state_density (w:Weights m):density w.state:=by
  refine ⟨rawState_psd _ _,?_⟩
  unfold Weights.state
  rw[rawState_trace _ _ w.alpha_nonneg w.beta_nonneg,sum_add_distrib,w.total,Complex.ofReal_one]

theorem rawState_pt (alpha beta:Coeff m)(ha:∀i,0≤alpha i)(hb:∀i,0≤beta i):
    pt (rawState alpha beta)=crossDiagonal alpha beta+typeSwap (crossCoeff alpha beta):=by
  rw[rawState_expand alpha beta ha hb,pt_add,crossDiagonal_pt,pt_sum]
  unfold typeSwap weightedDiag
  rw[outer_sum_l,outer_sum_r,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw[pt_smul,pt_add,outer_smul_l,outer_smul_r,Complex.conj_ofReal,←smul_add]
  simp[firstKet,secondKet,ffKet,diagKet,pt_matrixUnit,evec,add_comm]

theorem state_PPT_of_no_active (w:Weights m)(h:¬w.entangled):(pt w.state).PosSemidef:=by
  unfold Weights.state
  rw[rawState_pt _ _ w.alpha_nonneg w.beta_nonneg]
  have hc:crossCoeff w.alpha w.beta=fun _=>0:=by
    funext i
    have hi:¬w.active i:=fun hi=>h ⟨i,hi⟩
    unfold crossCoeff
    by_cases ha:w.alpha i=0
    · simp[ha]
    · have hb:w.beta i=0:=by
        by_contra! hb
        exact hi ⟨lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm ha),
          lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm hb)⟩
      simp[hb]
  have he:typeSwap (fun _ :Fin m=>0)=0:=by
    unfold typeSwap weightedDiag
    simp
    ext i j
    simp
  rw[hc,he,add_zero]
  exact crossDiagonal_psd _ _ w.alpha_nonneg w.beta_nonneg

/-- Existing fully checked iid pair-state type/count tools apply to
every normalized cross profile with positive Alice/Bob flag weight,
not just the optimized channel input. -/
def Weights.a (w:Weights m):ℝ:=∑i:Fin m,w.alpha i
/-- At zero total alpha, any fixed probability profile factors the
zero array. This convention avoids excluding those physical states
from the dilution endpoint. -/
def Weights.q (w:Weights m):Coeff m:=fun i=>if w.a=0 then 1/(m:ℝ) else w.alpha i/w.a

theorem Weights.m_pos (w:Weights m):0<m:=by
  by_contra! hm
  have h:m=0:=by omega
  subst m
  have he:=w.total
  simp at he

theorem Weights.a_nonneg (w:Weights m):0≤w.a:=sum_nonneg fun i _=>w.alpha_nonneg i
theorem Weights.a_pos (w:Weights m)(h:w.entangled):0<w.a:=by
  obtain ⟨i,hi⟩:=h
  exact hi.1.trans_le (Finset.single_le_sum (f:=w.alpha)
    (fun j _=>w.alpha_nonneg j) (mem_univ i))
theorem Weights.alpha_zero_of_a_zero (w:Weights m)(h:w.a=0)(i:Fin m):w.alpha i=0:=by
  have hle:w.alpha i≤w.a:=Finset.single_le_sum (f:=w.alpha)
    (fun j _=>w.alpha_nonneg j) (mem_univ i)
  linarith[w.alpha_nonneg i]
theorem Weights.q_prob_all (w:Weights m):probability w.q:=by
  by_cases h:w.a=0
  · unfold q
    simp only[h,ite_true]
    refine ⟨fun i=>by positivity,?_⟩
    rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr w.m_pos.ne']
  · have ha:0<w.a:=lt_of_le_of_ne w.a_nonneg (Ne.symm h)
    unfold q
    simp only[h,ite_false]
    refine ⟨fun i=>div_nonneg (w.alpha_nonneg i) ha.le,?_⟩
    rw[←sum_div]
    exact div_self h

theorem Weights.q_prob (w:Weights m)(ha:0<w.a):probability w.q:=w.q_prob_all
theorem Weights.aq_all (w:Weights m)(i:Fin m):w.a*w.q i=w.alpha i:=by
  by_cases h:w.a=0
  · rw[h,zero_mul,w.alpha_zero_of_a_zero h i]
  · unfold q
    rw[ite_eq_right h]
    field_simp[h] <;> ring
theorem Weights.aq (w:Weights m)(ha:0<w.a)(i:Fin m):w.a*w.q i=w.alpha i:=w.aq_all i
theorem Weights.a_beta_total (w:Weights m):w.a+∑i:Fin m,w.beta i=1:=w.total
theorem state_as_pair_all (w:Weights m):
    w.state=pairState w.q w.a w.beta:=by
  unfold Weights.state rawState pairState
  apply sum_congr rfl
  intro i _
  unfold pairKet
  rw[one_mul,w.aq_all i]

theorem state_as_pair (w:Weights m)(ha:0<w.a):
    w.state=pairState w.q w.a w.beta:=state_as_pair_all w

namespace Root
variable {w:Weights m}(c:Root w)

def tiltedState:Op (Bip m):=rawState c.A c.B

theorem tilt_pt_exact:pt c.tiltedState=crossDiagonal c.A c.B+(c.S:ℂ) • typeSwap c.y:=by
  unfold tiltedState
  rw[rawState_pt _ _ c.A_nonneg c.B_nonneg]
  have h:crossCoeff c.A c.B=fun i=>c.S*c.y i:=funext c.sqrt_AB
  rw[h]
  congr 1
  have hv:weightedDiag (fun i=>c.S*c.y i)=(c.S:ℂ) • weightedDiag c.y:=by
    unfold weightedDiag
    rw[Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw[smul_smul,Complex.ofReal_mul]
  unfold typeSwap
  rw[hv,outer_smul_l,outer_smul_r,Complex.conj_ofReal,smul_add]

theorem ff_y_norm_plus:inner (ffKet m+weightedDiag c.y) (ffKet m+weightedDiag c.y)=2:=by
  simp only[inner_add_l,inner_add_r,ff_norm,weightedDiag_norm c.y c.y_sum_sq,
    ff_weighted_zero,weighted_ff_zero,zero_add,add_zero]
  norm_num
theorem ff_y_norm_minus:inner (ffKet m-weightedDiag c.y) (ffKet m-weightedDiag c.y)=2:=by
  simp only[inner_sub_l,inner_sub_r,ff_norm,weightedDiag_norm c.y c.y_sum_sq,
    ff_weighted_zero,weighted_ff_zero,sub_zero,zero_sub,sub_neg_eq_add]
  norm_num

/-- The tilted actual density has PT positive-decomposition trace
budget one, matching its exact physical star spectrum. No new
trace-norm formalization is needed for the operational converse. -/
theorem tilt_budget:budget (pt c.tiltedState) 1:=by
  let P:=crossDiagonal c.A c.B+((c.S/2:ℝ):ℂ) • ketProj (ffKet m+weightedDiag c.y)
  let Q:=((c.S/2:ℝ):ℂ) • ketProj (ffKet m-weightedDiag c.y)
  have hp:0≤c.S/2:=div_nonneg c.S_pos.le (by norm_num)
  refine ⟨P,Q,(crossDiagonal_psd _ _ c.A_nonneg c.B_nonneg).add
    (psd_smul_real (ketProj_psd _) hp),psd_smul_real (ketProj_psd _) hp,?_,?_⟩
  · rw[c.tilt_pt_exact]
    unfold P Q typeSwap
    ext i j
    simp only[proj_outer,outer_add_l,outer_add_r,outer_sub_l,outer_sub_r,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  · unfold P Q
    rw[trR_add,trR_smul,trR_smul,crossDiagonal_trace]
    have hP:trR (ketProj (ffKet m+weightedDiag c.y))=2:=by
      unfold trR;rw[proj_outer,trace_outer,c.ff_y_norm_plus];norm_num
    have hQ:trR (ketProj (ffKet m-weightedDiag c.y))=2:=by
      unfold trR;rw[proj_outer,trace_outer,c.ff_y_norm_minus];norm_num
    rw[hP,hQ,sum_add_distrib,c.sum_AB]
    linarith

end Root

theorem wordTensor_budget_one{X:Op (Bip m)}(hX:budget X 1)(N:ℕ):
    budget (wordTensor X N) 1:=by
  rw[wordTensor_relabel]
  apply relabel_budget
  induction N with
  | zero=>
    change budget (1:Op (PUnit×PUnit)) 1
    exact psd_budget Matrix.PosSemidef.one 1 (by simp[trR])
  | succ N ih=>
    change budget (btensor X (powBip X N)) 1
    simpa using budget_btensor hX ih

#print axioms state_density
#print axioms state_as_pair
#print axioms Root.tilt_budget
#print axioms wordTensor_budget_one
end
end Cross
end General
end PlatypusPPT
