module

public import EBMagic.ChannelExpand

@[expose] public section

namespace EBMagic
open scoped BigOperators Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
lemma corr_autocorr (ψ:G→ℝ)(i j a:G):corrWeight ψ i j a=
    ∑v:G,(ψ v*ψ (v+a))*(ψ (v+(i+j))*ψ (v+(i+j)+a)):=by
  unfold corrWeight
  calc
    _=∑v:G,ψ (i+(v+i))*ψ (j+(v+i))*ψ (j+a+(v+i))*ψ (i+a+(v+i)):=
      (sum_shift (fun x=>ψ (i+x)*ψ (j+x)*ψ (j+a+x)*ψ (i+a+x)) i).symm
    _=_:=by
      apply Finset.sum_congr rfl;intro v _
      have h1:i+(v+i)=v:=by rw[show i+(v+i)=v+(i+i) by ac_rfl,add_self,add_zero]
      have h2:j+(v+i)=v+(i+j):=by ac_rfl
      have h3:j+a+(v+i)=v+(i+j)+a:=by ac_rfl
      have h4:i+a+(v+i)=v+a:=by rw[show i+a+(v+i)=(v+a)+(i+i) by ac_rfl,add_self,add_zero]
      rw[h1,h2,h3,h4];ring
lemma corr_walsh (ψ:G→ℝ)(i j a:G):corrWeight ψ i j a=∑b:G,prob ψ a b*ch b (i+j):=by
  rw[corr_autocorr]
  have h:=walsh_autocorr (fun v=>ψ v*ψ (v+a)) (i+j)
  rw[h]
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro b _
  unfold prob
  ring
lemma pauli_mix_entry (ψ:G→ℝ)(ρ:Op)(i j:G):
    pauliMix ψ ρ i j=∑a:G,((∑ b:G,prob ψ a b*ch b (i+j):ℝ):ℂ)*ρ (i+a) (j+a):=by
  unfold pauliMix
  simp only[Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,conjPauli]
  apply Finset.sum_congr rfl;intro a _
  simp_rw[←mul_assoc,←Complex.ofReal_mul,←Finset.sum_mul,←Complex.ofReal_sum]
lemma channel_is_pauli (ψ:G→ℝ)(ρ:Op):channel ψ ρ=pauliMix ψ ρ:=by
  ext i j
  rw[channel_entry_cov,pauli_mix_entry]
  simp_rw[corr_walsh]
#print axioms channel_is_pauli
end EBMagic
