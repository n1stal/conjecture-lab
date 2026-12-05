module
public import GHRAAllBumpTarget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology InnerProductSpace
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

/-- For any point-null probability with uniformly integrable logarithmic rows,
there is a bounded zero-mean density perturbation with positive potential on
all but an arbitrarily small mass. No equilibrium hypothesis is required. -/
theorem general_density_bump [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (e : ℝ) (he : 0<e) :
    ∃ f : K→ℝ, BoundedDens f ∧ (∫ x,f x ∂μ)=0 ∧
      ∃ G : Set K, MeasurableSet G ∧ 1-2*e<μ.real G ∧
        ∀ x∈G, 1/2 ≤ densityPotential μ f x := by
  obtain ⟨A,ψ,hψ,hA,hae,hb,hψoutside,horth⟩ := general_bump_target hK hr e he
  obtain ⟨f,hf,hfm,happ⟩ := general_densityPotential_approx hr ψ hψ horth
    (e/4) (by positivity)
  let err:=fun x=> (densityPotential μ f x-ψ x)^2
  have herr : Integrable err μ :=
    ((densityPotential_memLp hr hf).sub hψ).integrable_sq
  let B : Set K := {x | (1/4:ℝ) ≤ err x}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (((densityPotential_measurable (μ:=μ) hf.1).sub hb.1).pow_const (2:ℕ))
  have hBc : μ.real B < e := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (μ:=μ) (f:=err) (Eventually.of_forall fun x=>sq_nonneg _) herr (1/4)
    change (1/4:ℝ)*μ.real B ≤ ∫ x,err x ∂μ at hm
    change (∫ x,err x ∂μ)<e/4 at happ
    linarith
  let G := (A∪B)ᶜ
  have hG : MeasurableSet G := (hA.union hB).compl
  refine ⟨f,hf,hfm,G,hG,?_,?_⟩
  · have hsum:=measureReal_union_le (μ:=μ) A B
    have hc := measureReal_compl (μ:=μ) (hA.union hB)
    change μ.real G = μ.real Set.univ - μ.real (A∪B) at hc
    rw [probReal_univ] at hc
    linarith
  · intro x hx
    have hxA : x∉A := fun h=>hx (Or.inl h)
    have hxB : x∉B := fun h=>hx (Or.inr h)
    have hψ1 : ψ x=1 := hψoutside x hxA
    have hsq : (densityPotential μ f x-1)^2 < 1/4 := by
      have hh : err x < 1/4 := lt_of_not_ge hxB
      simpa [err,hψ1] using hh
    by_contra! hn
    nlinarith

#print axioms general_density_bump
end GHRAOne
