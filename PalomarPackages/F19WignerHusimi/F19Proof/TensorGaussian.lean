module
public import F19Proof.CoherentGaussian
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

def tensorWave {m:ℕ}(f:Fin m→ℝ→ℂ):Wave m := fun y=>∏ i,f i (y i)
def tensorChirp {m:ℕ}(z:Fin m→ℂ):Wave m:=tensorWave (fun i=>chirp (z i))

theorem coherent_tensor {m:ℕ}(r:Phase m)(y:Pos m):
    coherent r y=∏ i:Fin m,coherentOne (r i) (y i):=by
  unfold coherent vacuum coherentOne posSq realDot
  push_cast
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,position,momentum,←Complex.exp_sum,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←inv_pow]
  let E:ℂ:=Complex.I * (∑ i:Fin m, (↑(r i).2:ℂ)*↑(y i-(1/2:ℝ)*(r i).1))
  let F:ℂ:=-(∑ i:Fin m, (↑(y i-(r i).1):ℂ)*↑(y i-(r i).1))/2
  let C:ℂ:=((↑(fourthRoot Real.pi):ℂ)⁻¹)^m
  change Complex.exp E*(C*Complex.exp F) = C*_
  calc
    _=C*Complex.exp (E+F):=by rw [Complex.exp_add]; ring
    _=_:=by
      apply congrArg (fun a:ℂ=>C*Complex.exp a)
      unfold E F
      rw [Finset.mul_sum,←Finset.sum_neg_distrib,Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi; push_cast; ring

theorem tensor_cross {m:ℕ}(f g:Fin m→ℝ→ℂ)(r:Phase m):
    crossWigner (tensorWave f) (tensorWave g) r=
      ∏ i:Fin m,oneCross (f i) (g i) (r i).1 (r i).2 :=by
  unfold crossWigner tensorWave oneCross realDot
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow]
  congr 1
  rw [←integral_fintype_prod_volume_eq_prod]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y=>by
    push_cast
    simp only [Finset.mul_sum,Complex.exp_sum]
    simp [Pi.add_apply,Pi.sub_apply,position,momentum,star_prod,Finset.prod_mul_distrib,
      mul_assoc]

theorem tensor_amp {m:ℕ}(f:Fin m→ℝ→ℂ)(r:Phase m):
    coherentAmp (tensorWave f) r=∏ i:Fin m,∫ y:ℝ,star (coherentOne (r i) y)*f i y :=by
  unfold coherentAmp tensorWave
  rw [←integral_fintype_prod_volume_eq_prod]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y=>by
    change star (coherent r y)*(∏ i,f i (y i))=∏ i,star (coherentOne (r i) (y i))*f i (y i)
    rw [coherent_tensor,star_prod,Finset.prod_mul_distrib]

theorem tensor_chirp_cross {m:ℕ}(z w:Fin m→ℂ)(r:Phase m):
    crossWigner (tensorChirp z) (tensorChirp w) r=
      ∏ i,oneCross (chirp (z i)) (chirp (w i)) (r i).1 (r i).2:=tensor_cross _ _ _

theorem tensor_chirp_amp {m:ℕ}(z:Fin m→ℂ)(r:Phase m):
    coherentAmp (tensorChirp z) r=∏ i,oneAmp (z i) (r i):=tensor_amp _ _

theorem tensor_chirp_norm {m:ℕ}(z:Fin m→ℂ)(hz:∀i,0<(z i).re):
    normSqWave (tensorChirp z)=1:=by
  unfold normSqWave tensorChirp tensorWave
  simp_rw [norm_prod,←Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_prod (fun i:Fin m=>fun y:ℝ=>‖chirp (z i) y‖^2)]
  simp [chirp_normalized _ (hz _)]

theorem tensor_chirp_sq_integrable {m:ℕ}(z:Fin m→ℂ)(hz:∀i,0<(z i).re):
    Integrable (fun y=>‖tensorChirp z y‖^2):=by
  unfold tensorChirp tensorWave
  simp_rw [norm_prod,←Finset.prod_pow]
  exact Integrable.fintype_prod (fun i=>chirp_integrable_sq _ (hz i))

theorem tensor_chirp_continuous {m:ℕ}(z:Fin m→ℂ):Continuous (tensorChirp z):=by
  unfold tensorChirp tensorWave chirp; fun_prop

theorem tensor_chirp_cross_continuous {m:ℕ}(z w:Fin m→ℂ)
    (hz:∀i,0<(z i).re)(hw:∀i,0<(w i).re):
    Continuous (fun r=>crossWigner (tensorChirp z) (tensorChirp w) r):=by
  simp_rw [tensor_chirp_cross]
  apply continuous_finsetProd _
  intro i hi
  exact (oneCross_continuous _ _ (hz i) (hw i)).comp (continuous_apply i)

theorem tensor_chirp_cross_integrable {m:ℕ}(z w:Fin m→ℂ)
    (hz:∀i,0<(z i).re)(hw:∀i,0<(w i).re):
    Integrable (fun r=>‖crossWigner (tensorChirp z) (tensorChirp w) r‖):=by
  simp_rw [tensor_chirp_cross,norm_prod]
  exact Integrable.fintype_prod (fun i=>oneCross_abs_integrable _ _ (hz i) (hw i))

theorem tensor_chirp_amp_integrable {m:ℕ}(z:Fin m→ℂ)(hz:∀i,0<(z i).re):
    Integrable (fun r=>‖coherentAmp (tensorChirp z) r‖):=by
  simp_rw [tensor_chirp_amp,norm_prod]
  exact Integrable.fintype_prod (fun i=>oneAmp_abs_integrable _ (hz i))

theorem tensor_chirp_cross_norm {m:ℕ}(z w:Fin m→ℂ):
    crossNorm (tensorChirp z) (tensorChirp w)=∏ i,oneCrossNorm (z i) (w i):=by
  unfold crossNorm oneCrossNorm
  simp_rw [tensor_chirp_cross,norm_prod]
  exact integral_fintype_prod_volume_eq_prod (fun i:Fin m=>fun r:ℝ×ℝ=>‖oneCross (chirp (z i)) (chirp (w i)) r.1 r.2‖)

theorem tensor_chirp_N {m:ℕ}(z:Fin m→ℂ):
    coherentNorm (tensorChirp z)=∏ i,oneN (z i):=by
  unfold coherentNorm oneN
  simp_rw [tensor_chirp_amp,norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i:Fin m=>fun r:ℝ×ℝ=>‖oneAmp (z i) r‖),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow]

end
end F19
