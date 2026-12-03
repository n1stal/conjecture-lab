module

public import EBMagic.PhysicalCore
public import EBMagic.WitnessArithmetic

@[expose] public section


namespace EBMagic
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
noncomputable def e:Ket:=fun i=>if i=0 then 1 else 0
noncomputable def f:Ket:=fun _=>(t:ℂ)
noncomputable def W:Op:=outer e e+outer f f-(c:ℂ) • (outer e f+outer f e)
noncomputable def wEval (A:Op):ℝ:=(tracePair W A).re
noncomputable def α (s:Ket):ℂ:=s 0
noncomputable def β (s:Ket):ℂ:=(t:ℂ)*(∑ i:G,s i)
noncomputable def γ (s:Ket):ℂ:=α s * star (β s)
lemma tracePair_add_left (A B C:Op):tracePair (A+B) C=tracePair A C+tracePair B C:=by
  simp [tracePair,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
lemma tracePair_add_right (A B C:Op):tracePair A (B+C)=tracePair A B+tracePair A C:=by
  simp [tracePair,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
lemma tracePair_sub_left (A B C:Op):tracePair (A-B) C=tracePair A C-tracePair B C:=by
  simp [tracePair,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma tracePair_smul_left (r:ℂ)(A B:Op):tracePair (r • A) B=r*tracePair A B:=by
  simp only [tracePair,Matrix.smul_apply,smul_eq_mul]
  simp_rw[mul_assoc,←Finset.mul_sum]
lemma tracePair_smul_right (r:ℂ)(A B:Op):tracePair A (r • B)=r*tracePair A B:=by
  simp only [tracePair,Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ a b:ℂ,a*(r*b)=r*(a*b) by intros;ring,←Finset.mul_sum]
lemma tracePair_sum_right {I:Type*}[Fintype I](A:Op)(B:I→Op):tracePair A (∑ i,B i)=∑ i,tracePair A (B i):=by
  unfold tracePair
  simp_rw[Matrix.sum_apply, Finset.mul_sum]
  calc
    _ = ∑ i:G,∑ r:I,∑j:G,A i j * B r j i := by
      apply Finset.sum_congr rfl;intro i _;rw[Finset.sum_comm]
    _ = _ := Finset.sum_comm
lemma tracePair_outer (v w s q:Ket):tracePair (outer v w) (outer s q)=overlap w s*overlap q v:=by
  unfold tracePair outer overlap
  rw [Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
lemma overlap_star (v w:Ket):star (overlap v w)=overlap w v:=by
  unfold overlap
  simp [map_sum,map_mul,star_star,mul_comm]
lemma overlap_e (s:Ket):overlap e s=α s:=by
  classical
  unfold overlap e α
  rw[Finset.sum_eq_single (0:G)]
  · simp
  · intro i _ hi;simp [hi]
  · simp
lemma overlap_f (s:Ket):overlap f s=β s:=by
  simp [overlap,f,β,←Finset.mul_sum]
lemma overlap_e' (s:Ket):overlap s e=star (α s):=by rw[←overlap_star,overlap_e]
lemma overlap_f' (s:Ket):overlap s f=star (β s):=by rw[←overlap_star,overlap_f]
lemma normSq_real (z:ℂ):(z*star z).re=Complex.normSq z:=by
  simp [Complex.mul_re,Complex.normSq_apply]
lemma gamma_sq (s:Ket):(γ s).re*(γ s).re+(γ s).im*(γ s).im=Complex.normSq (α s)*Complex.normSq (β s):=by
  rw[←Complex.normSq_apply,γ,Complex.normSq_mul,Complex.star_def,Complex.normSq_conj]
lemma eval_pure (s:Ket):wEval (pure s)=Complex.normSq (α s)+Complex.normSq (β s)-2*c*(γ s).re:=by
  unfold wEval W pure
  rw[tracePair_sub_left,tracePair_add_left,tracePair_smul_left,tracePair_add_left]
  simp_rw[tracePair_outer,overlap_e,overlap_f,overlap_e',overlap_f']
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,γ]
  simp[Complex.normSq_apply]
  ring
lemma eval_sum {I:Type*}[Fintype I](A:I→Op):wEval (∑ i,A i)=∑i,wEval (A i):=by
  unfold wEval
  rw[tracePair_sum_right]
  exact map_sum Complex.reAddGroupHom _ _
lemma eval_smul_real (r:ℝ)(A:Op):wEval ((r:ℂ) • A)=r*wEval A:=by
  unfold wEval
  rw[tracePair_smul_right]
  simp[Complex.mul_re]
lemma eval_pure_pure (v w:Ket):tracePair (pure v) (pure w)=overlap v w*star (overlap v w):=by
  unfold pure;rw[tracePair_outer,overlap_star]
end EBMagic
