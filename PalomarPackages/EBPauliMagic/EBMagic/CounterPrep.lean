module

public import EBMagic.CounterSeed

@[expose] public section

namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
lemma alpha_prep (x z:G):α (prepVec seed x z)=(A x z/rS:ℝ):=by
  unfold α prepVec seed A
  simp [zero_add, mul_div_assoc]
lemma beta_prep (x z:G):β (prepVec seed x z)=((t*H z/rS:ℝ):ℂ):=by
  unfold β prepVec seed
  rw[←Complex.ofReal_sum]
  have h:(∑i:G,ch z (i+x)*(u (i+x)/rS))=H z/rS:=by
    simp only [←mul_div_assoc,←Finset.sum_div]
    apply congrArg (fun r:ℝ=>r/rS)
    exact sum_shift (fun i=>ch z i*u i) x
  rw[h,←Complex.ofReal_mul]
  apply congrArg (fun r:ℝ=>(r:ℂ))
  ring
lemma eval_prep (x z:G):wEval (prep seed x z)=(E x z-24*F x z)/(128*S):=by
  unfold prep
  rw[eval_pure,alpha_prep,beta_prep]
  simp only[Complex.normSq_ofReal,γ,alpha_prep,beta_prep,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re]
  calc
    _=((A x z)^2+(t*t)*(H z)^2-(2*c*t)*(A x z*H z))/(rS^2):=by
      field_simp [ne_of_gt rS_pos]
    _=_:=by rw[t_sq,twoct,rSsq,E,F];ring
lemma overlap_add_right (a b d:Ket):overlap a (b+d)=overlap a b+overlap a d:=by
  simp[overlap,mul_add,Finset.sum_add_distrib]
lemma overlap_input (s:Ket):overlap s input=((1/rN:ℝ):ℂ)*(star (α s)+star (β s)):=by
  unfold overlap input
  simp_rw[show ∀ a b:ℂ,star a*(((1/rN:ℝ):ℂ)*b)=((1/rN:ℝ):ℂ)*(star a*b) by intros;ring,←Finset.mul_sum]
  have h:(∑i:G,star (s i)*(e i+f i))=overlap s e+overlap s f:=overlap_add_right s e f
  rw[h,overlap_e',overlap_f']
lemma overlap_prep_input (x z:G):overlap (prepVec seed x z) input=(((A x z+t*H z)/(rS*rN):ℝ):ℂ):=by
  rw[overlap_input,alpha_prep,beta_prep]
  simp only[Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_add,←Complex.ofReal_mul]
  apply congrArg (fun r:ℝ=>(r:ℂ))
  ring
lemma measurement (x z:G):tracePair (prep seed x z) (pure input)=(((E x z+16*Real.sqrt 2*F x z)/(128*S*N0):ℝ):ℂ):=by
  unfold prep
  rw[eval_pure_pure,overlap_prep_input]
  simp only[Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  apply congrArg (fun r:ℝ=>(r:ℂ))
  have h:(A x z+t*H z)^2=(E x z+16*Real.sqrt 2*F x z)/128:=by
    unfold E F
    calc
      _=(A x z)^2+2*t*(A x z*H z)+(t*t)*(H z)^2:=by ring
      _=_:=by rw[t_sq];unfold t;ring
  calc
    _=(A x z+t*H z)^2/(rS^2*rN^2):=by
      field_simp [ne_of_gt rS_pos,ne_of_gt rN_pos]
    _=_:=by rw[h,rSsq,rNsq];ring
#print axioms measurement
#print axioms eval_prep
end EBMagic
