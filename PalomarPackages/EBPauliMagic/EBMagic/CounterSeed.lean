module

public import EBMagic.ChannelBase
public import EBMagic.WitnessEval
public import EBMagic.CounterArithmetic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable def rS:ℝ:=Real.sqrt S
noncomputable def N0:ℝ:=2*(1+t)
noncomputable def rN:ℝ:=Real.sqrt N0
lemma rS_pos:0<rS:=Real.sqrt_pos.2 S_pos
lemma N0_pos:0<N0:=by unfold N0;linarith[t_pos]
lemma rN_pos:0<rN:=Real.sqrt_pos.2 N0_pos
lemma rSsq:rS^2=S:=Real.sq_sqrt (le_of_lt S_pos)
lemma rNsq:rN^2=N0:=Real.sq_sqrt (le_of_lt N0_pos)
noncomputable def seed (i:G):ℝ:=u i/rS
lemma seed_norm:(∑i:G,seed i*seed i)=1:=by
  have h (i:G):seed i*seed i=(u i)^2/S:=by
    unfold seed
    calc
      _=(u i/rS)^2:=by ring
      _=_:=by rw[div_pow,rSsq]
  simp_rw[h,←Finset.sum_div,U2_exact]
  exact div_self (ne_of_gt S_pos)
noncomputable def input : Ket:=fun i=>((1/rN:ℝ):ℂ)*(e i+f i)
lemma input_real (i:G):input i=((((if i=0 then (1:ℝ) else 0)+t)/rN:ℝ):ℂ):=by
  unfold input e f
  by_cases hi:i=0 <;> simp [hi,div_eq_mul_inv] <;> ring
lemma input_norm:ketNorm input=1:=by
  classical
  have h (i:G):Complex.normSq (input i)=((if i=0 then (1:ℝ) else 0)+t)^2/N0:=by
    rw[input_real,Complex.normSq_ofReal,←pow_two,div_pow,rNsq]
  unfold ketNorm
  simp_rw[h,←Finset.sum_div]
  have hh (i:G):((if i=0 then (1:ℝ) else 0)+t)^2=(if i=0 then 1+2*t else 0)+t^2:=by
    split <;> ring
  simp only[hh,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,card_G,d,nsmul_eq_mul]
  have ts:t^2=1/128:=by simpa[pow_two] using t_sq
  rw[ts]
  have hh:1+2*t+128*(1/128)=N0:=by unfold N0;ring
  change (1+2*t+128*(1/128))/N0=1
  rw[hh]
  exact div_self (ne_of_gt N0_pos)
#print axioms seed_norm
#print axioms input_norm
end EBMagic
