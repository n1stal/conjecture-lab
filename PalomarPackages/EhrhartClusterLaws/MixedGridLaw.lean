module
public import MixedTorusChart
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
open Finset Set Module MeasureTheory Filter UnitAddTorus
open scoped Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {N:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm N ι r)
noncomputable def uniformBase:Measure (baseLayers s):=(Nat.card (baseLayers s):ENNReal)⁻¹ • Measure.count
noncomputable instance baseFintype:Fintype (baseLayers s):=Fintype.ofFinite _
instance uniformBaseProb:IsProbabilityMeasure (uniformBase s):=by
  constructor
  simp [uniformBase,Nat.card_eq_fintype_card,Measure.count_apply_finite,ENNReal.inv_mul_cancel,
    Fintype.card_ne_zero]
instance uniformBaseInv:(uniformBase s).IsAddRightInvariant:=by unfold uniformBase;infer_instance
noncomputable def freeVolume:Measure (UnitAddTorus (freeIndex s)):=Measure.pi fun _=>AddCircle.haarAddCircle
instance freeVolumeProb:IsProbabilityMeasure (freeVolume s):=by unfold freeVolume;infer_instance
instance freeVolumeInv:(freeVolume s).IsAddRightInvariant:=by unfold freeVolume;infer_instance
instance layerProdBorel:BorelSpace (baseLayers s × UnitAddTorus (freeIndex s)):=Prod.borelSpace
noncomputable def mixedLaw:Measure (baseLayers s × UnitAddTorus (freeIndex s)):= (uniformBase s).prod (freeVolume s)
instance mixedLawProb:IsProbabilityMeasure (mixedLaw s):=by unfold mixedLaw;infer_instance
instance mixedLawInv:(mixedLaw s).IsAddRightInvariant:=by
  unfold mixedLaw
  exact Measure.prod.instIsAddRightInvariant
noncomputable def embedMixed:(baseLayers s × UnitAddTorus (freeIndex s)) →+ UnitAddTorus ι:=
  (annihilator N).subtype.comp (mixedEquiv s).toAddMonoidHom
theorem embedMixedContinuous:Continuous (embedMixed s):=continuous_subtype_val.comp (mixed_continuous s)
theorem mixedTest_iff (w:ι→ℤ):
    (∀y,mFourier w (embedMixed s y)=1) ↔ w∈N:=by
  rw [← double_annihilator]
  exact ⟨fun h x=>by obtain ⟨y,rfl⟩:=(mixedEquiv s).surjective x;exact h y,
    fun h y=>h (mixedEquiv s y)⟩
/-- Uniform arithmetic-grid averages converge to the explicitly identified
mixed law: a uniform finite base and ordinary product Haar in the free directions. -/
theorem mixed_lattice_subsequence {d:ℕ}(L:ℕ→Submodule ℤ (Fin d→ℤ))
    [∀n,Fintype (annihilator (L n))]:
    ∃σ:ℕ→ℕ, StrictMono σ ∧ ∃M:Submodule ℤ (Fin d→ℤ),
    ∃r:ℕ,∃s:Basis.SmithNormalForm M (Fin d) r,
    (∀ᶠ n in atTop,annihilator (L (σ n))≤annihilator M) ∧
    ∀f:C(UnitAddTorus (Fin d),ℂ),
      Tendsto (fun n=>torusAverage (annihilator (L (σ n))) 0 f) atTop
        (𝓝 (imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) f)):=by
  classical
  obtain ⟨σ,hσ,M,stab,ev⟩:=stabilize_dual L
  obtain ⟨r,s⟩:=M.smithNormalForm (Pi.basisFun ℤ (Fin d))
  refine ⟨σ,hσ,M,r,s,?_,?_⟩
  · filter_upwards [ev] with n hn
    exact fun x hx w hw=>hx w (hn hw)
  · intro f
    let _ : BorelSpace (baseLayers s × UnitAddTorus (freeIndex s)):=Prod.borelSpace
    apply finite_groups_to_image_haar
    intro w
    filter_upwards [stab w] with n hn
    simpa only [double_annihilator,mixedTest_iff] using hn
#print axioms mixed_lattice_subsequence
end EhrhartCluster
