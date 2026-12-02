module
public import CoordinateCorrespondence
@[expose] public section
namespace FulcherCoord
open Module Submodule Set QMatroidConnectivity Classical
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

/- Matches the vector formulation of flatness in Fulcher Definition 2.2. -/
omit hD in theorem qflat_iff_vectors (r:Submodule F V→ℕ) (A:Submodule F V) :
    QFlat r A ↔ ∀ v:V,(v ∉ A) → r A < r (A⊔Submodule.span F {v}) := by
  constructor
  · intro h v hv
    have hv0:v≠0:=fun hv0=>hv (hv0 ▸ A.zero_mem)
    exact h _ (finrank_span_singleton hv0)
      (fun hle=>hv (hle (Submodule.subset_span (Set.mem_singleton v))))
  · intro h L hL hNot
    obtain ⟨v,hv⟩:=IsConcreteLE.not_le_iff_exists.mp hNot
    have he : L=Submodule.span F {v} := eq_span_singleton_of_mem_of_finrank_eq_one hL hv.1 (fun he => hv.2 (he ▸ A.zero_mem))
    exact he ▸ h v hv.2

variable {E:Type*} [hE:Fintype E] [hDec:DecidableEq E]

/-- Mathlib's coordinate subspace is exactly the span of the source's standard axes. -/
theorem coord_eq_span_axes (S:Set E) :
    coord (F:=F) S=Submodule.span F ((fun i:E=>Pi.single i (1:F)) '' S) := by
  unfold coord Pi.spanSubset
  simp only [Pi.basisFun_apply]

#print axioms qflat_iff_vectors
#print axioms coord_eq_span_axes
end
end FulcherCoord
