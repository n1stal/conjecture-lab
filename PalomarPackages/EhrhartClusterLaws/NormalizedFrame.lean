module
public import NormalizeCloud
public import ModeledCoefficients
public import ExtractClouds
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
variable {d:ℕ}
theorem frames_det_grow (S:ℕ→Finset (ZVec d))(A:ℕ→Matrix (Fin d) (Fin d) ℤ)(U:ℕ→Set (Fin d→ℝ))
    (h:∀n,NormalFrame (S n) (A n) (U n))(grow:Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop):
    Tendsto (fun n=>(A n).det.natAbs) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [grow.eventually_gt_atTop ((b:ℝ)*volume.real (normCube d))] with n hn
  by_contra! hh
  have B:=physical_real_volume (A n) (h n).1 (convexHull ℝ (U n))
  rw [(h n).2.2.2.2.2,torus_card_det _ (h n).1] at B
  have v:volume.real (convexHull ℝ (U n))≤volume.real (normCube d):=
    measureReal_mono (convexHull_min (h n).2.2.1 (normCube_convex d)) (normCube_compact d).measure_ne_top
  rw [B] at hn
  exact (not_lt_of_ge (mul_le_mul (by exact_mod_cast hh.le) v measureReal_nonneg (by positivity))) hn
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable {s:Basis.SmithNormalForm M ι r}
theorem GridFrame.subsequence {A:ℕ→Matrix ι ι ℤ} [f:∀n,Fintype (grids A n)](F:GridFrame s A)
    (σ:ℕ→ℕ)(hm:Tendsto σ atTop atTop): @GridFrame ι _ _ M r s (A ∘ σ) (fun n=>f (σ n)) :=by
  let (n:ℕ):Fintype (grids (A ∘ σ) n):=f (σ n)
  exact ⟨fun n=>F.nonsing (σ n),hm.eventually F.contains,fun g=>(F.tests g).comp hm⟩
variable {M':Submodule ℤ (Fin d→ℤ)}{s:Basis.SmithNormalForm M' (Fin d) r}
theorem adapted_shape (S:Finset (ZVec d))(A:Matrix (Fin d) (Fin d) ℤ)(U:Set (Fin d→ℝ))(h:NormalFrame S A U):
  rebuildMap s A '' convexHull ℝ (adaptEquiv s '' U)=vertexHull S:=by
  rw [show convexHull ℝ (adaptEquiv s '' U)=(adaptEquiv s) '' convexHull ℝ U from ((adaptEquiv s).toLinearMap.image_convexHull U).symm]
  rw [Set.image_image]
  exact h.2.2.2.2.2 ▸ congrArg (fun f:(Fin d→ℝ)→(Fin d→ℝ)=>f '' convexHull ℝ U)
    (show (fun x=>rebuildMap s A ((adaptEquiv s) x))=⇑(A.map Int.cast).toLin' by
       funext x;change (A.map Int.cast).toLin' ((adaptEquiv s).symm ((adaptEquiv s) x))=_;rw [LinearEquiv.symm_apply_apply])
theorem adapted_volume_floor (S:Finset (ZVec d))(A:Matrix (Fin d) (Fin d) ℤ)(U:Set (Fin d→ℝ))(h:NormalFrame S A U):
  (Nat.card (baseLayers s):ℝ)*volume.real (refSimplex d)≤volume.real (convexHull ℝ (adaptEquiv s '' U)):=by
  rw [show convexHull ℝ (adaptEquiv s '' U)=(adaptEquiv s) '' convexHull ℝ U from ((adaptEquiv s).toLinearMap.image_convexHull U).symm,adapt_volume]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (convexHull_mono h.2.2.2.1) (h.2.1.isCompact_convexHull ℝ).measure_ne_top) (by positivity)
#print axioms adapted_volume_floor
end EhrhartCluster
