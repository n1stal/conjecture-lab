module
public import MixedGridLaw
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
@[expose] public section
open Finset Set Module MeasureTheory Filter UnitAddTorus Topology
namespace EhrhartCluster
variable {B X:Type*} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace X]
noncomputable def empirical (f:B→X):ProbabilityMeasure X:=
  ProbabilityMeasure.map (⟨(Fintype.card B:ENNReal)⁻¹ • Measure.count,by
    constructor
    simp [Measure.count_apply_finite,ENNReal.inv_mul_cancel,Fintype.card_ne_zero]
    ⟩:ProbabilityMeasure B) f
theorem integral_empirical (f:B→X) {g:X→ℂ}(hg:Measurable g):
    (∫x,g x ∂(empirical f:Measure X))=(∑b,g (f b))/(Fintype.card B:ℂ):=by
  change (∫x,g x ∂(Measure.map f ((Fintype.card B:ENNReal)⁻¹ • Measure.count)))=_
  rw [integral_map (measurable_of_countable f).aemeasurable hg.aestronglyMeasurable,integral_smul_measure,integral_count]
  simp [Complex.real_smul,div_eq_inv_mul]
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def relocate (G:AddSubgroup (UnitAddTorus ι))(g:G):
    baseLayers s × UnitAddTorus (freeIndex s):=
  by classical exact if h:g.val∈annihilator M then (mixedEquiv s).symm ⟨g.val,h⟩ else 0
theorem embed_relocate (G:AddSubgroup (UnitAddTorus ι))(h:G≤annihilator M)(g:G):
    embedMixed s (relocate s G g)=g.val:=by
  classical
  unfold relocate
  rw [dite_eq_left (h g.property)]
  exact congrArg Subtype.val ((mixedEquiv s).apply_symm_apply _)
theorem weak_relocated (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (inM:∀ᶠ n in atTop,G n≤annihilator M)
    (test:∀f:C(UnitAddTorus ι,ℂ),Tendsto (fun n=>torusAverage (G n) 0 f) atTop
      (𝓝 (imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) f))):
    Tendsto (fun n=>empirical (relocate s (G n))) atTop
      (𝓝 (⟨mixedLaw s,inferInstance⟩:ProbabilityMeasure (baseLayers s × UnitAddTorus (freeIndex s)))):=by
  classical
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have E:Topology.IsClosedEmbedding (embedMixed s):=(embedMixedContinuous s).isClosedEmbedding
    (fun x y h=>(mixedEquiv s).injective (Subtype.ext h))
  obtain ⟨g,hg⟩:=f.toContinuousMap.exists_extension' E
  have point(x):g (embedMixed s x)=f x:=congrFun hg x
  have l:=test g
  have tgt:imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) g=
      ∫x,f x ∂mixedLaw s:=by
    change (∫x,g (embedMixed s x) ∂mixedLaw s)=_
    simp only [point]
  rw [tgt] at l
  apply l.congr'
  filter_upwards [inM] with n hn
  rw [integral_empirical _ f.continuous.measurable]
  change ((∑a:G n,g (0+a.val))/(Fintype.card (G n):ℂ))=_
  simp only [zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [←point,embed_relocate s (G n) hn b]
#print axioms weak_relocated
end EhrhartCluster
