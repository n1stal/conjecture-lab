module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace QFreeProduct
noncomputable section
universe u
variable {F K₁ K₂:Type u} [Field F] [Field K₁] [Field K₂] [Finite K₁] [Finite K₂]

/-- Two finite field extensions of the same field admit a common finite extension
whose two embeddings agree on the original field. -/
theorem common_finite_extension (f₁:F→+*K₁) (f₂:F→+*K₂) :
    ∃ (L:Type u) (hL:Field L), letI : Field L:=hL
    Finite L ∧ ∃ (g₁:K₁→+*L) (g₂:K₂→+*L), g₁.comp f₁=g₂.comp f₂ := by
  classical
  let A:=AlgebraicClosure K₁
  let : Algebra F K₂ := f₂.toAlgebra
  let : Algebra F A := ((algebraMap K₁ A).comp f₁).toAlgebra
  let : Module.Finite F K₂ := Module.Finite.of_finite
  let g : K₂ →ₐ[F] A := IsAlgClosed.lift
  let T : IntermediateField K₁ A := IntermediateField.adjoin K₁ (Set.range g)
  let : Finite (Set.range g):=inferInstance
  have hdim:FiniteDimensional K₁ T:=inferInstance
  let g₁ : K₁→+*T := algebraMap K₁ T
  let g₂ : K₂→+*T :=
    { toFun := fun x=>⟨g x,IntermediateField.subset_adjoin K₁ _ (Set.mem_range_self x)⟩
      map_one' := Subtype.ext (g.map_one)
      map_mul' := fun x y=>Subtype.ext (g.map_mul x y)
      map_zero' := Subtype.ext (g.map_zero)
      map_add' := fun x y=>Subtype.ext (g.map_add x y) }
  have hfin:Finite T := by
    let : Fintype K₁ := Fintype.ofFinite K₁
    let b := Module.finBasis K₁ T
    exact Finite.of_injective b.repr b.repr.injective
  refine ⟨T,inferInstance,hfin,g₁,g₂,?_⟩
  ext x
  change algebraMap K₁ A (f₁ x) = g (f₂ x)
  exact (g.commutes x).symm
#print axioms common_finite_extension
end
end QFreeProduct
