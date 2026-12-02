module
public import BlockSpecialization
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finite
@[expose] public section
namespace PureMulti
open Module Set Classical Cardinal
noncomputable section
universe u
variable (K:Type u)[Field K][Finite K]

theorem large_finite_extension (N:ℕ) :
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      N≤finrank K T := by
  have hInf:Infinite (AlgebraicClosure K):=inferInstance
  have hr : ℵ₀≤Module.rank K (AlgebraicClosure K):=by
    by_contra! h
    have hFinite:Module.Finite K (AlgebraicClosure K):=Module.rank_lt_aleph0_iff.mp h
    let :Module.Finite K (AlgebraicClosure K):=hFinite
    let hfin:Finite (AlgebraicClosure K):=Module.finite_of_finite K
    exact not_finite (AlgebraicClosure K)
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_rank (R:=K) (M:=AlgebraicClosure K) (n:=N)
    ((show (N:Cardinal)≤ℵ₀ by simp).trans hr)
  let T:=IntermediateField.adjoin K (Set.range v)
  let :Finite (Set.range v):=inferInstance
  have hf:FiniteDimensional K T:=inferInstance
  let w:Fin N→T:=fun i=>⟨v i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hw:LinearIndependent K w:=by
    apply LinearIndependent.of_comp (T.val.toLinearMap)
    exact hv
  refine ⟨T,hf,?_⟩
  simpa using hw.fintype_card_le_finrank
#print axioms large_finite_extension
end
end PureMulti
