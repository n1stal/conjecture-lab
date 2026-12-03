module
public import SupportSimulation
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Set Filter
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

/-- Two actual orientation probability arrays on the flag-sharing
cross support, not an abstract entropy profile. -/
structure Weights (m:ℕ) where
  alpha : Coeff m
  beta : Coeff m
  alpha_nonneg : ∀i,0≤alpha i
  beta_nonneg : ∀i,0≤beta i
  total : (∑i:Fin m,alpha i)+(∑i:Fin m,beta i)=1

variable {m:ℕ}

def Weights.active (w:Weights m) (i:Fin m):Prop:=0<w.alpha i∧0<w.beta i
def Weights.entangled (w:Weights m):Prop:=∃i:Fin m,w.active i

def discr (a b S:ℝ):ℝ:=(a+b+S)^2-4*a*b
def smallRoot (a b S:ℝ):ℝ:=(a+b+S-Real.sqrt (discr a b S))/2

theorem discr_nonneg {a b S:ℝ}(ha:0≤a)(hb:0≤b)(hS:0≤S):0≤discr a b S:=by
  unfold discr
  have h:=mul_nonneg hS (add_nonneg ha hb)
  nlinarith only[sq_nonneg (a-b),sq_nonneg S,h]

theorem smallRoot_nonneg {a b S:ℝ}(ha:0≤a)(hb:0≤b)(hS:0≤S):
    0≤smallRoot a b S:=by
  have h:Real.sqrt (discr a b S)≤a+b+S:=Real.sqrt_le_iff.mpr
    ⟨by linarith,by unfold discr;nlinarith only[mul_nonneg ha hb]⟩
  unfold smallRoot
  linarith

theorem smallRoot_le_alpha {a b S:ℝ}(ha:0≤a)(hb:0≤b)(hS:0≤S):
    smallRoot a b S≤a:=by
  have h:b-a+S≤Real.sqrt (discr a b S):=by
    by_cases h0:b-a+S≤0
    · exact h0.trans (Real.sqrt_nonneg _)
    · apply Real.le_sqrt_of_sq_le
      unfold discr
      nlinarith only[mul_nonneg ha hS]
  unfold smallRoot
  linarith

theorem smallRoot_comm (a b S:ℝ):smallRoot a b S=smallRoot b a S:=by
  unfold smallRoot discr
  rw[show a+b+S=b+a+S by ring,show 4*a*b=4*b*a by ring]

theorem smallRoot_le_beta {a b S:ℝ}(ha:0≤a)(hb:0≤b)(hS:0≤S):
    smallRoot a b S≤b:=by
  rw[smallRoot_comm];exact smallRoot_le_alpha hb ha hS

theorem smallRoot_balance {a b S:ℝ}(ha:0≤a)(hb:0≤b)(hS:0≤S):
    S*smallRoot a b S=(a-smallRoot a b S)*(b-smallRoot a b S):=by
  have he:=Real.sq_sqrt (discr_nonneg ha hb hS)
  unfold discr at he
  unfold smallRoot discr
  nlinarith only[he]

theorem smallRoot_pos {a b S:ℝ}(ha:0<a)(hb:0<b)(hS:0≤S):
    0<smallRoot a b S:=by
  refine lt_of_le_of_ne (smallRoot_nonneg ha.le hb.le hS) (Ne.symm ?_)
  intro h
  have he:=smallRoot_balance ha.le hb.le hS
  rw[h,mul_zero,sub_zero,sub_zero] at he
  exact (mul_pos ha hb).ne' he.symm

theorem smallRoot_continuous (a b:ℝ):Continuous (smallRoot a b):=by
  unfold smallRoot discr
  fun_prop

/-- Exact positive stationary scalar solution, including inactive labels.
Strict residual positivity follows, rather than being assumed. -/
structure Root (w:Weights m) where
  S : ℝ
  s : Coeff m
  S_pos : 0<S
  sum_s : ∑i:Fin m,s i=S
  nonneg : ∀i,0≤s i
  le_alpha : ∀i,s i≤w.alpha i
  le_beta : ∀i,s i≤w.beta i
  balance : ∀i,S*s i=(w.alpha i-s i)*(w.beta i-s i)

theorem root_exists (w:Weights m)(h: w.entangled):Nonempty (Root w):=by
  let g (S:ℝ):ℝ:=S-∑i:Fin m,smallRoot (w.alpha i) (w.beta i) S
  have hsumcont (T:Finset (Fin m)):
      Continuous (fun S:ℝ=>∑i∈T,smallRoot (w.alpha i) (w.beta i) S):=by
    induction T using Finset.induction_on with
    | empty=>simp;exact continuous_const
    | @insert i T hi ih=>simp only[sum_insert hi];exact (smallRoot_continuous _ _).add ih
  have hg:Continuous g:=continuous_id.sub (hsumcont univ)
  obtain ⟨i,hi,hj⟩:=h
  have h0:g 0<0:=by
    have hp:=smallRoot_pos hi hj (by norm_num:0≤(0:ℝ))
    have hs:=Finset.single_le_sum
      (f:=fun j:Fin m=>smallRoot (w.alpha j) (w.beta j) 0)
      (fun j _=>smallRoot_nonneg (w.alpha_nonneg j) (w.beta_nonneg j) (by norm_num))
      (mem_univ i)
    unfold g
    linarith
  have h1:g 1>0:=by
    have ha:∑i:Fin m,smallRoot (w.alpha i) (w.beta i) 1≤∑i:Fin m,w.alpha i:=
      sum_le_sum fun j _=>smallRoot_le_alpha (w.alpha_nonneg j) (w.beta_nonneg j) (by norm_num)
    have hb:∑i:Fin m,smallRoot (w.alpha i) (w.beta i) 1≤∑i:Fin m,w.beta i:=
      sum_le_sum fun j _=>smallRoot_le_beta (w.alpha_nonneg j) (w.beta_nonneg j) (by norm_num)
    unfold g
    linarith[w.total]
  obtain ⟨S,hS,hz⟩:=intermediate_value_Icc (by norm_num: (0:ℝ)≤1) hg.continuousOn
    (show (0:ℝ)∈Set.Icc (g 0) (g 1) from ⟨h0.le,h1.le⟩)
  have hSp:0<S:=by
    by_contra! hh
    have he:S=0:=le_antisymm hh hS.1
    rw[he] at hz
    exact h0.ne hz
  refine ⟨⟨S,fun i=>smallRoot (w.alpha i) (w.beta i) S,hSp,?_,?_,?_,?_,?_⟩⟩
  · unfold g at hz;linarith
  · exact fun i=>smallRoot_nonneg (w.alpha_nonneg i) (w.beta_nonneg i) hSp.le
  · exact fun i=>smallRoot_le_alpha (w.alpha_nonneg i) (w.beta_nonneg i) hSp.le
  · exact fun i=>smallRoot_le_beta (w.alpha_nonneg i) (w.beta_nonneg i) hSp.le
  · exact fun i=>smallRoot_balance (w.alpha_nonneg i) (w.beta_nonneg i) hSp.le

namespace Root
variable {w:Weights m}(c:Root w)

def A:Coeff m:=fun i=>w.alpha i-c.s i
def B:Coeff m:=fun i=>w.beta i-c.s i

theorem A_nonneg (i:Fin m):0≤c.A i:=sub_nonneg.mpr (c.le_alpha i)
theorem B_nonneg (i:Fin m):0≤c.B i:=sub_nonneg.mpr (c.le_beta i)

theorem A_pos (i:Fin m)(ha:0<w.alpha i):0<c.A i:=by
  refine lt_of_le_of_ne (c.A_nonneg i) (Ne.symm ?_)
  intro h
  have hsa:c.s i=w.alpha i:=by unfold A at h;linarith
  have he:=c.balance i
  rw[hsa,sub_self,zero_mul] at he
  exact (mul_pos c.S_pos ha).ne' he

theorem B_pos (i:Fin m)(hb:0<w.beta i):0<c.B i:=by
  refine lt_of_le_of_ne (c.B_nonneg i) (Ne.symm ?_)
  intro h
  have hsb:c.s i=w.beta i:=by unfold B at h;linarith
  have he:=c.balance i
  rw[hsb,sub_self,mul_zero] at he
  exact (mul_pos c.S_pos hb).ne' he

theorem s_zero_alpha (i:Fin m)(h:w.alpha i=0):c.s i=0:=le_antisymm (by simpa[h] using c.le_alpha i) (c.nonneg i)
theorem s_zero_beta (i:Fin m)(h:w.beta i=0):c.s i=0:=le_antisymm (by simpa[h] using c.le_beta i) (c.nonneg i)

theorem s_pos (i:Fin m)(h:w.active i):0<c.s i:=by
  refine lt_of_le_of_ne (c.nonneg i) (Ne.symm ?_)
  intro hz
  have he:=c.balance i
  rw[hz,mul_zero,sub_zero,sub_zero] at he
  exact (mul_pos h.1 h.2).ne' he.symm

theorem s_pos_iff (i:Fin m):0<c.s i↔w.active i:=
  ⟨fun h=>⟨h.trans_le (c.le_alpha i),h.trans_le (c.le_beta i)⟩,c.s_pos i⟩

theorem sum_AB : (∑i:Fin m,c.A i)+(∑i:Fin m,c.B i)=1-2*c.S:=by
  unfold A B
  simp only[sum_sub_distrib,c.sum_s]
  linarith[w.total]

theorem sum_prod_AB : ∑i:Fin m,c.A i*c.B i=c.S*c.S:=by
  simp_rw[A,B,←c.balance]
  rw[←mul_sum,c.sum_s]

theorem coordinate_antitone (d:Root w)(hS:c.S≤d.S)(i:Fin m):d.s i≤c.s i:=by
  by_contra! h
  have hdp:0<d.s i:=(c.nonneg i).trans_lt h
  have he1:c.S*c.s i<d.S*d.s i:=
    (mul_lt_mul_of_pos_left h c.S_pos).trans_le (mul_le_mul_of_nonneg_right hS hdp.le)
  have hA:d.A i≤c.A i:=by unfold A;linarith
  have hB:d.B i≤c.B i:=by unfold B;linarith
  have he2:d.A i*d.B i≤c.A i*c.B i:=mul_le_mul hA hB (d.B_nonneg i) (c.A_nonneg i)
  unfold A B at he2
  rw[←d.balance,←c.balance] at he2
  exact (not_lt_of_ge he2) he1

end Root

theorem root_unique_S {w:Weights m}(c d:Root w):c.S=d.S:=by
  apply le_antisymm
  · by_contra! h
    have he:∑i:Fin m,c.s i≤∑i:Fin m,d.s i:=sum_le_sum fun i _=>d.coordinate_antitone c h.le i
    rw[c.sum_s,d.sum_s] at he
    exact (not_lt_of_ge he) h
  · by_contra! h
    have he:∑i:Fin m,d.s i≤∑i:Fin m,c.s i:=sum_le_sum fun i _=>c.coordinate_antitone d h.le i
    rw[c.sum_s,d.sum_s] at he
    exact (not_lt_of_ge he) h

theorem root_unique_coordinates {w:Weights m}(c d:Root w):c.s=d.s:=by
  funext i
  have h:=root_unique_S c d
  exact le_antisymm (d.coordinate_antitone c h.symm.le i) (c.coordinate_antitone d h.le i)

#print axioms root_exists
#print axioms root_unique_S
#print axioms root_unique_coordinates
end
end Cross
end General
end PlatypusPPT
