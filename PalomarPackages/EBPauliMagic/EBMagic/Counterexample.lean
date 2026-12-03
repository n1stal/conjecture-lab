module

public import EBMagic.CounterPrep

@[expose] public section

namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
lemma output_branch (x z:G):wEval (tracePair (prep seed x z) (pure input) • prep seed x z)=
    ((E x z-24*F x z)*(E x z+16*Real.sqrt 2*F x z))/(128^2*S*S*N0):=by
  rw[measurement,eval_smul_real,eval_prep]
  ring
lemma output_inner (x:G):wEval (∑z:G,tracePair (prep seed x z) (pure input) • prep seed x z)=
    ∑z:G,((E x z-24*F x z)*(E x z+16*Real.sqrt 2*F x z))/(128^2*S*S*N0):=by
  rw[eval_sum]
  exact Finset.sum_congr rfl (fun z _=>output_branch x z)
lemma output_eval : wEval (channel seed (pure input))=(R+Real.sqrt 2*T)/(2*128^3*(1+t)*S*S):=by
  have hd:(1/128:ℂ)=((1/128:ℝ):ℂ):=by norm_num
  rw[channel,hd,eval_smul_real,eval_sum]
  have h:(∑x:G,wEval (∑z:G,tracePair (prep seed x z) (pure input) • prep seed x z))=
      ∑x:G,∑z:G,((E x z-24*F x z)*(E x z+16*Real.sqrt 2*F x z))/(128^2*S*S*N0):=
    Finset.sum_congr rfl (fun x _=>output_inner x)
  rw[h]
  simp only[←Finset.sum_div,numerator_exact]
  unfold N0
  have ht:0<1+t:=by linarith[t_pos]
  field_simp[ne_of_gt S_pos,ne_of_gt ht] <;> ring
lemma output_magic_witness:wEval (channel seed (pure input))<0:=by
  rw[output_eval]
  apply div_neg_of_neg_of_pos radical_neg
  have ht:0<1+t:=by linarith[t_pos]
  have hs:0<S:=S_pos
  positivity
#print axioms output_magic_witness
end EBMagic
