module
public import ExplicitSignature
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]

/-- Compatibility of two explicitly presented finite component lists. -/
def coverCompatible (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (C:Finset (Submodule K (RowFeature K V (r ⊤))))
    (D:Finset (Submodule K (RowFeature K W (s ⊤)))):Prop :=
  ∃L∈C,∃M∈D,∀v:BasisTest r s,∃x∈L,∃y∈M,mixedForm v.val x y≠0

variable [hFiniteF:Fintype F]
variable {E1 E2:Type*}[hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]

/-- Complete source characterization without any proof-dependent choices in
the statement: the independent finite signatures exist, are reduced, and
their compatibility exactly characterizes finite-extension representability. -/
theorem gluesing_luerssen_jany_open_problem_3_10a
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    ∃ (C:Finset (Submodule (AlgebraicClosure F)
      (RowFeature (AlgebraicClosure F) (E1→F) (r ⊤))))
      (D:Finset (Submodule (AlgebraicClosure F)
      (RowFeature (AlgebraicClosure F) (E2→F) (s ⊤)))),
      ReducedComponentCover (equationFeatures (algebraMap F (AlgebraicClosure F)) r) C ∧
      ReducedComponentCover (equationFeatures (algebraMap F (AlgebraicClosure F)) s) D ∧
      (FiniteSourceRep r s ↔ coverCompatible r s C D) := by
  let f:=algebraMap F (AlgebraicClosure F)
  let C:=equationSignatures f r
  let D:=equationSignatures f s
  refine ⟨C,D,linearComponents_spec (equationFeatures f r),
    linearComponents_spec (equationFeatures f s),?_⟩
  exact gluesing_luerssen_jany_direct_sum_explicit_characterization r s hr hs

/-- The same exact finite characterization applies over any specified field. -/
theorem source_matrix_finite_cover_iff (f:F→+*K)
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    ∃ (C:Finset (Submodule K (RowFeature K (E1→F) (r ⊤))))
      (D:Finset (Submodule K (RowFeature K (E2→F) (s ⊤)))),
      ReducedComponentCover (equationFeatures f r) C ∧
      ReducedComponentCover (equationFeatures f s) D ∧
      (SourceMatrixRep f r s ↔ coverCompatible r s C D) := by
  let C:=equationSignatures f r
  let D:=equationSignatures f s
  refine ⟨C,D,linearComponents_spec (equationFeatures f r),
    linearComponents_spec (equationFeatures f s),?_⟩
  exact source_matrix_explicit_signature_iff f r s hr hs

#print axioms gluesing_luerssen_jany_open_problem_3_10a
#print axioms source_matrix_finite_cover_iff
end
end QDirectSum
