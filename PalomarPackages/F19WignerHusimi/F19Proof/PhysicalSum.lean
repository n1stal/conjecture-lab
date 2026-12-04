module
public import F19Proof.PhysicalTranslation
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ENNReal ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def SquareWave {m:ℕ}(f:Wave m):Prop:=Continuous f ∧ Integrable (fun y=>‖f y‖^2)

theorem chirp_squareWave {m:ℕ}(z:Fin m→ℂ)(hz:∀i,0<(z i).re):
    SquareWave (tensorChirp z):=
  ⟨tensor_chirp_continuous z,tensor_chirp_sq_integrable z hz⟩

theorem translate_squareWave {m:ℕ}(f:Wave m)(hf:SquareWave f)(u:Pos m):
    SquareWave (waveTranslate u f):=by
  constructor
  · exact hf.1.comp (continuous_id.sub continuous_const)
  · simpa [waveTranslate,sub_eq_add_neg] using hf.2.comp_add_right (-u)

theorem vacuum_eq_chirp {m:ℕ}: (vacuum : Wave m)=tensorChirp (fun _:Fin m=>1):=by
  funext y
  unfold vacuum tensorChirp tensorWave chirp chirpAmp
  have hh:fourthRoot (1/Real.pi)=(fourthRoot Real.pi)⁻¹:=by
    unfold fourthRoot
    rw [one_div,Real.sqrt_inv,Real.sqrt_inv]
  simp only [Complex.one_re,hh,Complex.ofReal_inv,neg_mul,one_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Complex.exp_sum,←inv_pow]
  congr 1
  congr 1
  unfold posSq realDot
  push_cast
  rw [←Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi; ring

theorem coh_squareWave {m:ℕ}(r:Phase m):SquareWave (coherent r):=by
  have hv:SquareWave (vacuum : Wave m):=by
    rw [vacuum_eq_chirp]; exact chirp_squareWave _ (fun i=>by norm_num)
  have ht:=translate_squareWave _ hv (position r)
  refine ⟨?_,?_⟩
  · unfold coherent realDot; exact Continuous.mul (by fun_prop) ht.1
  · have he (y:Pos m):‖coherent r y‖^2=‖vacuum (y-position r)‖^2:=by
      unfold coherent
      rw [norm_mul,Complex.norm_exp]
      simp [Complex.mul_re]
    simpa only [he,waveTranslate] using ht.2

theorem mul_sq_integrable {m:ℕ}(f g:Wave m)(hf:SquareWave f)(hg:SquareWave g):
    Integrable (fun y=>star (f y)*g y):=by
  have h:Integrable (fun y=>(‖f y‖^2+‖g y‖^2)/2):=(hf.2.add hg.2).div_const _
  apply h.mono' (by exact (hf.1.star.mul hg.1).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y=>by
    rw [norm_mul]
    simp only [Complex.star_def,Complex.norm_conj]
    nlinarith [sq_nonneg (‖f y‖-‖g y‖)]

theorem amp_integrand_integrable {m:ℕ}(f:Wave m)(hf:SquareWave f)(r:Phase m):
    Integrable (fun y=>star (coherent r y)*f y):=
  mul_sq_integrable _ _ (coh_squareWave r) hf

theorem cross_integrand_integrable {m:ℕ}(f g:Wave m)(hf:SquareWave f)(hg:SquareWave g)(r:Phase m):
    Integrable (fun y:Pos m=>Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (f (position r+y))*g (position r-y)):=by
  let p:=position r
  have h1:SquareWave (fun y=>f (p+y)):=⟨hf.1.comp (continuous_const.add continuous_id),hf.2.comp_add_left p⟩
  have h2:SquareWave (fun y=>g (p-y)):=by
    refine ⟨hg.1.comp (continuous_const.sub continuous_id),?_⟩
    simpa only [sub_eq_add_neg] using (hg.2.comp_add_left p).comp_neg
  have h:=mul_sq_integrable _ _ h1 h2
  have hmeas:Continuous (fun y:Pos m=>Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))):=by
    unfold realDot; fun_prop
  have hprod:Integrable (fun y:Pos m=>Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        (star (f (p+y))*g (p-y))) :=
      h.bdd_mul (c:=1) hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y=>by
        simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im])
  simpa [p,mul_assoc] using hprod

theorem amp_sum {m:ℕ}{ι:Type*}[Fintype ι](f:ι→Wave m)(hf:∀i,SquareWave (f i))(r:Phase m):
    coherentAmp (fun y=>∑i,f i y) r=∑i,coherentAmp (f i) r:=by
  unfold coherentAmp
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi=>amp_integrand_integrable _ (hf i) r)]

theorem cross_sum {m:ℕ}{ι:Type*}[Fintype ι](f:ι→Wave m)(hf:∀i,SquareWave (f i))(r:Phase m):
    crossWigner (fun y=>∑i,f i y) (fun y=>∑i,f i y) r=
      ∑i,∑j,crossWigner (f i) (f j) r:=by
  unfold crossWigner
  have he (y:Pos m):Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (∑i,f i (position r+y))*(∑j,f j (position r-y)) =
        ∑i,∑j,Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (f i (position r+y))*f j (position r-y):=by
    simp [star_sum,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i hi=>integrable_finsetSum _
        (fun j hj=>cross_integrand_integrable _ _ (hf i) (hf j) r))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj=>cross_integrand_integrable _ _ (hf i) (hf j) r),Finset.mul_sum]

theorem squareWave_sum {m:ℕ}{ι:Type*}[Fintype ι](f:ι→Wave m)(hf:∀i,SquareWave (f i)):
    SquareWave (fun y=>∑i,f i y):=by
  refine ⟨continuous_finsetSum _ (fun i hi=>(hf i).1),?_⟩
  have hh (i j:ι):Integrable (fun y=>star (f i y)*f j y):=mul_sq_integrable _ _ (hf i) (hf j)
  have hsum:Integrable (fun y=>∑i,∑j,star (f i y)*f j y):=
    integrable_finsetSum _ (fun i hi=>integrable_finsetSum _ (fun j hj=>hh i j))
  have he (y:Pos m):‖∑i,f i y‖^2=‖∑i,∑j,star (f i y)*f j y‖:=by
    have he' : (∑i,∑j,star (f i y)*f j y)=star (∑i,f i y)*(∑j,f j y):=by
      simp [star_sum,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [he',norm_mul]
    simp only [Complex.star_def,Complex.norm_conj,pow_two]
  simpa only [he] using hsum.norm

end
end F19
