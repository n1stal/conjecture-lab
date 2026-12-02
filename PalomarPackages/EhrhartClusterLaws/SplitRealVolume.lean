module
public import RealBasisChart
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def splitReal : (ι→ℝ)≃ᵐ((Fin r→ℝ)×(freeIndex s→ℝ)):=by
  classical
  let e:=Equiv.ofInjective s.f s.f.injective
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _:ι=>ℝ) (fun i=>i∈range s.f)).trans
    ((MeasurableEquiv.piCongrLeft (fun _:Fin r=>ℝ) e.symm).prodCongr (MeasurableEquiv.refl _))
omit [Fintype ι] in
theorem splitReal_apply (x:ι→ℝ):splitReal s x=(fun j=>x (s.f j),fun j=>x j.val):=by
  classical
  apply Prod.ext
  · funext j
    change (Equiv.piCongrLeft (fun _:Fin r=>ℝ) (Equiv.ofInjective s.f s.f.injective).symm _ j)=_
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  · rfl
theorem splitReal_preserving:MeasurePreserving (splitReal s):=by
  classical
  let e:=Equiv.ofInjective s.f s.f.injective
  have H:=volume_preserving_piEquivPiSubtypeProd (fun _:ι=>ℝ) (fun i=>i∈range s.f)
  have G:=volume_measurePreserving_piCongrLeft (fun _:Fin r=>ℝ) e.symm
  rw [Measure.volume_eq_prod] at H
  have Ef : (Subtype.fintype (fun i=>i∈range s.f)) = (fintypeRange s.f) := Subsingleton.elim _ _
  rw [Ef] at H
  have t:=(G.prod (MeasurePreserving.id (volume:Measure (freeIndex s→ℝ)))).comp H
  rw [←Measure.volume_eq_prod] at t
  exact t
theorem splitReal_volume (C:Set (ι→ℝ)):volume.real (splitReal s '' C)=volume.real C:=by
  have H:=(splitReal_preserving s).measure_preimage_equiv (splitReal s '' C)
  rw [Set.preimage_image_eq _ (splitReal s).injective] at H
  exact congrArg ENNReal.toReal H.symm
noncomputable def baseDilation : ((Fin r→ℝ)×(freeIndex s→ℝ))→ₗ[ℝ]((Fin r→ℝ)×(freeIndex s→ℝ)):=
  LinearMap.prodMap (Matrix.diagonal (fun j=>((s.a j).natAbs:ℝ))).toLin' LinearMap.id
omit [Fintype ι] [DecidableEq ι] in
theorem baseDilation_apply (p:(Fin r→ℝ)×(freeIndex s→ℝ)):
    baseDilation s p=(fun j=>((s.a j).natAbs:ℝ)*p.1 j,p.2):=by
  classical
  apply Prod.ext
  · funext j
    simp [baseDilation,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  · rfl
theorem baseDilation_volume (K:Set ((Fin r→ℝ)×(freeIndex s→ℝ))):
    volume.real (baseDilation s '' K)=(Nat.card (baseLayers s):ℝ)*volume.real K:=by
  classical
  let _:Measure.IsAddHaarMeasure (volume:Measure ((Fin r→ℝ)×(freeIndex s→ℝ))):=by
    rw [Measure.volume_eq_prod];infer_instance
  have D:LinearMap.det (baseDilation s)=(Nat.card (baseLayers s):ℝ):=by
    rw [base_card_product]
    simp only [baseDilation,LinearMap.det_prodMap,LinearMap.det_toLin',Matrix.det_diagonal,LinearMap.det_id,mul_one,Nat.cast_prod]
  unfold Measure.real
  rw [volume.addHaar_image_linearMap,D,abs_of_nonneg (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
#print axioms splitReal_volume
#print axioms baseDilation_volume
end EhrhartCluster
