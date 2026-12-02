module
public import RebuildCounts
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology Metric
open scoped Pointwise
namespace EhrhartCluster
variable {ι I F E:Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
structure LayersTrack (C:I→Set E)(D:ℕ→I→Set E):Prop where
  cp:∀i,IsCompact (C i)
  cv:∀i,Convex ℝ (C i)
  non:∀i,(C i).Nonempty
  dp:∀n i,IsCompact (D n i)
  dv:∀n i,Convex ℝ (D n i)
  nd:∀n i,(D n i).Nonempty
  tr:∀u:ℝ,0<u→∀ᶠ n in atTop,∀i,(∀x∈D n i,∃y∈C i,dist x y≤u)∧
      (∀y∈C i,∃x∈D n i,dist y x≤u)
section Vol
variable [MeasureSpace (F×E)] [BorelSpace (F×E)] [FiniteDimensional ℝ (F×E)] [Measure.IsAddHaarMeasure (volume:Measure (F×E))]
theorem LayersTrack.hull_volume {C:I→Set E}{D:ℕ→I→Set E}(L:LayersTrack C D)(b:I→F):
    Tendsto (fun n=>volume.real (mixedHull b (D n))) atTop (𝓝 (volume.real (mixedHull b C))):=by
  apply moving_body_volume (mixedHull b C) (fun n=>mixedHull b (D n)) (mixed_compact _ _ L.cp L.cv L.non)
    (convex_convexHull ℝ _) (fun _=>convex_convexHull ℝ _)
    (fun n=>mixed_compact _ _ (L.dp n) (L.dv n) (L.nd n))
  intro t ht;filter_upwards [L.tr t ht] with n H
  exact ⟨mixed_track_full _ _ _ (L.dv n) L.cv (L.nd n) L.non t ht.le (fun i=>(H i).1),
    mixed_track_full _ _ _ L.cv (L.dv n) L.non (L.nd n) t ht.le (fun i=>(H i).2)⟩
end Vol
variable [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
variable (A:ℕ→Matrix ι ι ℤ)
def grids:=fun n=>annihilator (rowLattice (A n))
structure GridFrame [∀n,Fintype (grids A n)]:Prop where
  nonsing:∀n,(A n).det≠0
  contains:∀ᶠ n in atTop,grids A n≤annihilator M
  tests:∀f:C(UnitAddTorus ι,ℂ),Tendsto (fun n=>torusAverage (grids A n) 0 f) atTop
      (𝓝 (imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) f))
theorem modeled_counts [Nonempty (freeIndex s)] [∀n,Fintype (grids A n)]
    (F:GridFrame s A)(b:I→Fin r→ℤ)(C:I→Set (freeIndex s→ℝ))(D:ℕ→I→Set (freeIndex s→ℝ))
    (L:LayersTrack C D)(m:ℕ):
    Tendsto (fun n=>(Nat.card (latticePoints ((m:ℝ) • (rebuildMap s (A n) '' mixedHull (fun i=>zcast (b i)) (D n)))):ℝ)/
      Fintype.card (grids A n)) atTop (𝓝 (mixedSum b C m/(Nat.card (baseLayers s):ℝ))) :=by
  have B(a:Fin r→ℤ):=whole_section_count_limit s (grids A) F.contains F.tests a
    {x|(zcast a,x)∈(m:ℝ) • mixedHull (fun i=>zcast (b i)) C}
    (fun n=>{x|(zcast a,x)∈(m:ℝ) • mixedHull (fun i=>zcast (b i)) (D n)})
    (dilated_fibre_compact _ _ L.cp L.cv L.non _ _) (dilated_fibre_convex _ _ _ _)
    (fun n=>dilated_fibre_compact _ _ (L.dp n) (L.dv n) (L.nd n) _ _) (fun n=>dilated_fibre_convex _ _ _ _)
    (moving_slices_tracking _ _ _ L.cv L.non L.dv L.nd L.tr _ (Nat.cast_nonneg m) _)
  have S:=tendsto_finsetSum (baseIndices b m) (fun a _=>B a)
  rw [←Finset.sum_div] at S
  apply S.congr'
  filter_upwards [F.contains] with n hn
  rw [rebuilt_count_layers s _ (F.nonsing n) hn b _ (L.dp n) (L.dv n) (L.nd n) m,Nat.cast_sum,Finset.sum_div]
  rfl
#print axioms modeled_counts
end EhrhartCluster
