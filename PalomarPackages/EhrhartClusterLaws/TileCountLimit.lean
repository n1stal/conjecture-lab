module
public import TileBijection
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
theorem empirical_real {B X:Type*} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace X](f:B→X)(S:Set X)(ms:MeasurableSet S):
    (empirical f:Measure X).real S=(Nat.card {b:B // f b∈S}:ℝ)/Fintype.card B:=by
  classical
  let T:=f ⁻¹' S
  have E:(empirical f:Measure X) S=(Fintype.card B:ENNReal)⁻¹*(Measure.count T):=by
    change (Measure.map f ((Fintype.card B:ENNReal)⁻¹ • Measure.count)) S=_
    rw [Measure.map_apply (measurable_of_countable f) ms,smul_apply];rfl
  change ((empirical f:Measure X) S).toReal=_
  rw [E,Measure.count_apply_finite T (Set.toFinite T),←Set.ncard_eq_toFinset_card T (Set.toFinite T)]
  have N:T.ncard=Nat.card {b:B //f b∈S}:=rfl
  rw [N]
  simp [div_eq_inv_mul]
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
theorem tile_count_weak_limit (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (inM:∀ᶠ n in atTop,G n≤annihilator M)
    (test:∀f:C(UnitAddTorus ι,ℂ),Tendsto (fun n=>torusAverage (G n) 0 f) atTop
      (𝓝 (imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) f)))
    (a:Fin r→ℤ)(t z:freeIndex s→ℝ)(C:Set (freeIndex s→ℝ))(S:ℕ→Set (freeIndex s→ℝ))
    (cp:IsCompact C)(cv:Convex ℝ C)(hz:z∉C)(cs:∀n,IsCompact (S n))(cn:∀n,Convex ℝ (S n))
    (ev:∀ᶠ n in atTop,z∉S n)
    (tr:∀u:ℝ,0<u→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤u)∧
      (∀y∈C,∃x∈S n,dist y x≤u)):
    Tendsto (fun n=>(Nat.card (tilePoints s (G n) a t (S n)):ℝ)/Fintype.card (G n)) atTop
      (𝓝 (volume.real (C∩boxIoc t)/(Nat.card (baseLayers s):ℝ))) :=by
  classical
  let β:ProbabilityMeasure (baseLayers s):=⟨uniformBase s,inferInstance⟩
  have H:=slice_convergence_tile β (fun n=>empirical (relocate s (G n)))
    (weak_relocated s G inM test) (baseClass s a) t z C S cv cp.isClosed hz cn (fun n=>(cs n).isClosed) ev tr
  let U:=C∩boxIoc t
  have hU:volume U≠⊤:=ne_top_of_le_ne_top cp.measure_ne_top (measure_mono inter_subset_left)
  have ss:(β:Measure (baseLayers s)) {baseClass s a}=(Nat.card (baseLayers s):ENNReal)⁻¹:=by
    change ((Nat.card (baseLayers s):ENNReal)⁻¹ • Measure.count) _=_
    simp
  rw [ss] at H
  have hh:(Nat.card (baseLayers s):ENNReal)⁻¹≠⊤:=by simp [Nat.card_eq_fintype_card,Fintype.card_ne_zero]
  have H' := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top hh hU)).comp H
  have eq:( (Nat.card (baseLayers s):ENNReal)⁻¹*volume U).toReal=volume.real U/(Nat.card (baseLayers s):ℝ):=by
    simp [measureReal_def,div_eq_inv_mul]
  rw [eq] at H'
  apply H'.congr'
  filter_upwards [inM] with n hn
  change (empirical (relocate s (G n)):Measure (baseLayers s × UnitAddTorus (freeIndex s))).real _=_
  rw [empirical_real _ _ ((measurableSet_singleton _).prod ((cubeLift_measurable t) (cs n).measurableSet))]
  congr 2
  exact (Nat.card_congr (tileBijection s (G n) a t (S n) hn)).symm
#print axioms tile_count_weak_limit
end EhrhartCluster
