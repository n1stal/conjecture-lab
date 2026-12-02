module
public import SpectralSolution
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*}[hK:Field K][hC:CharZero K]

/-- No subfamily of the spectral invariant algebra can be a parameter
system either: enlarging coefficients to the entire invariant spectral
algebra would preserve finite generation. -/
theorem spectral_subfamily_parameters_fail (n:ℕ) (hn:3≤n)
    (A:Subalgebra K (GraphPoly K n)) (hA:A≤spectralAlgebra K n):
    ¬∃S:Finset (GraphPoly K n),∀p:GraphPoly K n,
      IsGraphInvariant K n p↔p∈Submodule.span A (S:Set (GraphPoly K n)):=by
  rintro ⟨S,hS⟩
  apply universal_spectral_parameters_fail K n hn
  refine ⟨S,fun p=>⟨?_,?_⟩⟩
  · intro hp
    have hm: p∈Submodule.span A (S:Set (GraphPoly K n)):=(hS p).mp hp
    clear hp
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul r x hx ih =>
      exact Submodule.smul_mem _ (⟨r.val,hA r.property⟩:spectralAlgebra K n) ih
  · intro hp
    induction hp using Submodule.span_induction with
    | mem x hx => exact (hS x).mpr (Submodule.subset_span hx)
    | zero =>
      intro σ
      exact map_zero _
    | add x y hx hy ihx ihy => exact invariant_add K n ihx ihy
    | smul r x hx ih =>
      change IsGraphInvariant K n (r.val*x)
      exact invariant_mul K n (spectralAlgebra_invariant n r.property) ih

#print axioms spectral_subfamily_parameters_fail
end
end ShapiroNullcone
