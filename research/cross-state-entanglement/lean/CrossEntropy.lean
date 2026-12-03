module
public import CrossRoot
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

variable {m:ℕ}{w:Weights m}

def Weights.cost (w:Weights m):ℝ:=∑i:Fin m,chooseExp (w.alpha i+w.beta i) (w.beta i)

namespace Root
variable (c:Root w)

def logA (i:Fin m):ℝ:=Real.log (w.alpha i/c.A i)
def logB (i:Fin m):ℝ:=Real.log (w.beta i/c.B i)
def localRate (i:Fin m):ℝ:=w.alpha i*c.logA i+w.beta i*c.logB i
def rate:ℝ:=∑i:Fin m,c.localRate i
def y:Coeff m:=fun i=>Real.sqrt (c.s i/c.S)

theorem y_nonneg (i:Fin m):0≤c.y i:=Real.sqrt_nonneg _
theorem y_sq (i:Fin m):c.y i*c.y i=c.s i/c.S:=by
  unfold y;rw[←pow_two,Real.sq_sqrt (div_nonneg (c.nonneg i) c.S_pos.le)]
theorem y_sum_sq:∑i:Fin m,c.y i*c.y i=1:=by
  simp_rw[c.y_sq]
  rw[←Finset.sum_div,c.sum_s,div_self c.S_pos.ne']
theorem y_le_one (i:Fin m):c.y i≤1:=by
  have h:=Finset.single_le_sum (f:=fun j:Fin m=>c.y j*c.y j)
    (fun j _=>mul_nonneg (c.y_nonneg j) (c.y_nonneg j)) (mem_univ i)
  rw[c.y_sum_sq] at h
  nlinarith only[h,c.y_nonneg i,sq_nonneg (c.y i-1)]

theorem s_le_S (i:Fin m):c.s i≤c.S:=by
  rw[←c.sum_s]
  exact Finset.single_le_sum (f:=c.s) (fun j _=>c.nonneg j) (mem_univ i)

theorem sqrt_AB (i:Fin m):Real.sqrt (c.A i)*Real.sqrt (c.B i)=c.S*c.y i:=by
  rw[←Real.sqrt_mul (c.A_nonneg i)]
  have h:c.A i*c.B i=c.S*c.s i:=(c.balance i).symm
  rw[h,show c.S*c.s i=c.S^2*(c.s i/c.S) by field_simp[c.S_pos.ne'] <;> ring,
    Real.sqrt_mul (sq_nonneg c.S),Real.sqrt_sq c.S_pos.le]
  rfl

theorem logA_nonneg (i:Fin m):0≤c.logA i:=by
  unfold logA
  by_cases h:w.alpha i=0
  · simp[h]
  · have hp:0<w.alpha i:=lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm h)
    apply Real.log_nonneg
    apply (le_div_iff₀ (c.A_pos i hp)).2
    unfold A
    linarith[c.nonneg i]
theorem logB_nonneg (i:Fin m):0≤c.logB i:=by
  unfold logB
  by_cases h:w.beta i=0
  · simp[h]
  · have hp:0<w.beta i:=lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm h)
    apply Real.log_nonneg
    apply (le_div_iff₀ (c.B_pos i hp)).2
    unfold B
    linarith[c.nonneg i]
theorem localRate_nonneg (i:Fin m):0≤c.localRate i:=
  add_nonneg (mul_nonneg (w.alpha_nonneg i) (c.logA_nonneg i))
    (mul_nonneg (w.beta_nonneg i) (c.logB_nonneg i))
theorem rate_nonneg:0≤c.rate:=sum_nonneg fun i _=>c.localRate_nonneg i

theorem localRate_pos (i:Fin m)(hi:w.active i):0<c.localRate i:=by
  have hs:=c.s_pos i hi
  have ha:0<c.logA i:=by
    unfold logA
    apply Real.log_pos
    apply (lt_div_iff₀ (c.A_pos i hi.1)).2
    unfold A
    linarith
  exact add_pos_of_pos_of_nonneg (mul_pos hi.1 ha)
    (mul_nonneg hi.2.le (c.logB_nonneg i))
theorem rate_pos (h:w.entangled):0<c.rate:=by
  obtain ⟨i,hi⟩:=h
  exact (c.localRate_pos i hi).trans_le
    (Finset.single_le_sum (f:=c.localRate) (fun j _=>c.localRate_nonneg j) (mem_univ i))

theorem ratio_zero (a:ℝ):a*Real.log (a/a)=0:=by
  by_cases h:a=0 <;> simp[h]

theorem localRate_zero (i:Fin m)(hs:c.s i=0):c.localRate i=0:=by
  unfold localRate logA logB A B
  rw[hs,sub_zero,sub_zero,ratio_zero,ratio_zero,add_zero]

/-- Exact local entropy/type exponent at the stationary root. -/
theorem local_type_rate (i:Fin m):
    chooseExp (w.beta i) (c.s i)+chooseExp (w.alpha i) (c.s i)+
      c.s i*Real.log (c.y i*c.y i)=c.localRate i:=by
  by_cases hz:c.s i=0
  · simp[hz,c.localRate_zero i hz]
  · have hs:0<c.s i:=lt_of_le_of_ne (c.nonneg i) (Ne.symm hz)
    obtain ⟨ha,hb⟩:=(c.s_pos_iff i).1 hs
    have hA:=c.A_pos i ha
    have hB:=c.B_pos i hb
    have hbalance:c.S*c.s i=c.A i*c.B i:=c.balance i
    have hlog:Real.log c.S+Real.log (c.s i)=Real.log (c.A i)+Real.log (c.B i):=by
      rw[←Real.log_mul c.S_pos.ne' hs.ne',hbalance,Real.log_mul hA.ne' hB.ne']
    rw[c.y_sq,Real.log_div hs.ne' c.S_pos.ne']
    unfold chooseExp xlog localRate logA logB
    change w.beta i*Real.log (w.beta i)-c.s i*Real.log (c.s i)-c.B i*Real.log (c.B i)+
      (w.alpha i*Real.log (w.alpha i)-c.s i*Real.log (c.s i)-c.A i*Real.log (c.A i))+
      c.s i*(Real.log (c.s i)-Real.log c.S)=_
    rw[Real.log_div ha.ne' hA.ne',Real.log_div hb.ne' hB.ne']
    have hAeq:c.A i=w.alpha i-c.s i:=rfl
    have hBeq:c.B i=w.beta i-c.s i:=rfl
    -- Substitute only the multiplicative residual coefficients, not log arguments.
    linear_combination -c.s i*hlog-Real.log (c.A i)*hAeq-Real.log (c.B i)*hBeq

theorem typeRate_eq:
    ∑i:Fin m,(chooseExp (w.beta i) (c.s i)+chooseExp (w.alpha i) (c.s i)+
      c.s i*Real.log (c.y i*c.y i))=c.rate:=by
  unfold rate;simp_rw[c.local_type_rate]

def pureOpt (_c:Root w) (i:Fin m):ℝ:=w.alpha i*w.beta i/(w.alpha i+w.beta i)

theorem s_le_pureOpt (i:Fin m)(hi:w.active i):c.s i≤c.pureOpt i:=by
  have hs:=mul_le_mul_of_nonneg_right (c.s_le_S i) (c.nonneg i)
  have he:=c.balance i
  unfold pureOpt
  apply (le_div_iff₀ (add_pos hi.1 hi.2)).2
  nlinarith only[hs,he]

theorem s_lt_S_of_other (i j:Fin m)(hij:i≠j)(hj:w.active j):c.s i<c.S:=by
  classical
  have hs:∑k∈(univ:Finset (Fin m)).erase i,c.s k>0:=
    (c.s_pos j hj).trans_le (Finset.single_le_sum (f:=c.s) (fun k _=>c.nonneg k)
      (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩))
  have he:=Finset.sum_erase_add (s:=(univ:Finset (Fin m))) (f:=c.s) (mem_univ i)
  rw[c.sum_s] at he
  linarith

theorem s_lt_pureOpt (i j:Fin m)(hi:w.active i)(hj:w.active j)(hij:i≠j):
    c.s i<c.pureOpt i:=by
  have hs:=mul_lt_mul_of_pos_right (c.s_lt_S_of_other i j hij hj) (c.s_pos i hi)
  have he:=c.balance i
  unfold pureOpt
  apply (lt_div_iff₀ (add_pos hi.1 hi.2)).2
  nlinarith only[hs,he]

include c in
theorem cost_expansion (i:Fin m)(hi:w.active i):
    chooseExp (w.alpha i+w.beta i) (w.beta i)=
      w.alpha i*Real.log ((w.alpha i+w.beta i)/w.alpha i)+
      w.beta i*Real.log ((w.alpha i+w.beta i)/w.beta i):=by
  unfold chooseExp xlog
  rw[add_sub_cancel_right,Real.log_div (add_pos hi.1 hi.2).ne' hi.1.ne',
    Real.log_div (add_pos hi.1 hi.2).ne' hi.2.ne']
  ring

theorem residual_pure_alpha (i:Fin m)(hi:w.active i):
    w.alpha i-c.pureOpt i=w.alpha i*w.alpha i/(w.alpha i+w.beta i):=by
  unfold pureOpt
  field_simp[(add_pos hi.1 hi.2).ne'] <;> ring
theorem residual_pure_beta (i:Fin m)(hi:w.active i):
    w.beta i-c.pureOpt i=w.beta i*w.beta i/(w.alpha i+w.beta i):=by
  unfold pureOpt
  field_simp[(add_pos hi.1 hi.2).ne'] <;> ring

theorem logA_pure_le (i:Fin m)(hi:w.active i):
    c.logA i≤Real.log ((w.alpha i+w.beta i)/w.alpha i):=by
  have hr:w.alpha i*w.alpha i/(w.alpha i+w.beta i)≤c.A i:=by
    rw[←c.residual_pure_alpha i hi];unfold A;linarith[c.s_le_pureOpt i hi]
  unfold logA
  apply Real.log_le_log (div_pos hi.1 (c.A_pos i hi.1))
  apply (div_le_iff₀ (c.A_pos i hi.1)).2
  have ht:=mul_le_mul_of_nonneg_left hr (div_pos (add_pos hi.1 hi.2) hi.1).le
  have he:(w.alpha i+w.beta i)/w.alpha i*(w.alpha i*w.alpha i/(w.alpha i+w.beta i))=w.alpha i:=by
    field_simp[hi.1.ne',(add_pos hi.1 hi.2).ne'] <;> ring
  rw[he] at ht
  linarith
theorem logB_pure_le (i:Fin m)(hi:w.active i):
    c.logB i≤Real.log ((w.alpha i+w.beta i)/w.beta i):=by
  have hr:w.beta i*w.beta i/(w.alpha i+w.beta i)≤c.B i:=by
    rw[←c.residual_pure_beta i hi];unfold B;linarith[c.s_le_pureOpt i hi]
  unfold logB
  apply Real.log_le_log (div_pos hi.2 (c.B_pos i hi.2))
  apply (div_le_iff₀ (c.B_pos i hi.2)).2
  have ht:=mul_le_mul_of_nonneg_left hr (div_pos (add_pos hi.1 hi.2) hi.2).le
  have he:(w.alpha i+w.beta i)/w.beta i*(w.beta i*w.beta i/(w.alpha i+w.beta i))=w.beta i:=by
    field_simp[hi.2.ne',(add_pos hi.1 hi.2).ne'] <;> ring
  rw[he] at ht
  linarith

theorem localRate_le_cost (i:Fin m):
    c.localRate i≤chooseExp (w.alpha i+w.beta i) (w.beta i):=by
  by_cases hi:w.active i
  · rw[c.cost_expansion i hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (c.logA_pure_le i hi) hi.1.le)
      (mul_le_mul_of_nonneg_left (c.logB_pure_le i hi) hi.2.le)
  · by_cases ha:w.alpha i=0
    · rw[c.localRate_zero i (c.s_zero_alpha i ha),ha,zero_add,chooseExp_self]
    · have hb:w.beta i=0:=by
        by_contra! h
        exact hi ⟨lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm ha),
          lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm h)⟩
      rw[c.localRate_zero i (c.s_zero_beta i hb),hb,chooseExp_zero]

theorem rate_le_cost:c.rate≤w.cost:=sum_le_sum fun i _=>c.localRate_le_cost i

theorem localRate_lt_cost_of_other (i j:Fin m)(hi:w.active i)(hj:w.active j)(hij:i≠j):
    c.localRate i<chooseExp (w.alpha i+w.beta i) (w.beta i):=by
  have hr:w.alpha i*w.alpha i/(w.alpha i+w.beta i)<c.A i:=by
    rw[←c.residual_pure_alpha i hi];unfold A;linarith[c.s_lt_pureOpt i j hi hj hij]
  have hl:c.logA i<Real.log ((w.alpha i+w.beta i)/w.alpha i):=by
    unfold logA
    apply Real.log_lt_log (div_pos hi.1 (c.A_pos i hi.1))
    apply (div_lt_iff₀ (c.A_pos i hi.1)).2
    have ht:=mul_lt_mul_of_pos_left hr (div_pos (add_pos hi.1 hi.2) hi.1)
    have he:(w.alpha i+w.beta i)/w.alpha i*(w.alpha i*w.alpha i/(w.alpha i+w.beta i))=w.alpha i:=by
      field_simp[hi.1.ne',(add_pos hi.1 hi.2).ne'] <;> ring
    rw[he] at ht
    linarith
  rw[c.cost_expansion i hi]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl hi.1)
    (mul_le_mul_of_nonneg_left (c.logB_pure_le i hi) hi.2.le)

theorem rate_lt_cost_of_two (i j:Fin m)(hi:w.active i)(hj:w.active j)(hij:i≠j):
    c.rate<w.cost:=by
  unfold rate Weights.cost
  exact Finset.sum_lt_sum (fun k _=>c.localRate_le_cost k)
    ⟨i,mem_univ i,c.localRate_lt_cost_of_other i j hi hj hij⟩

end Root
#print axioms Root.local_type_rate
#print axioms Root.rate_lt_cost_of_two

end
end Cross
end General
end PlatypusPPT
