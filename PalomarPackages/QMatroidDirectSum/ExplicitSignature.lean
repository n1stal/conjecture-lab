module
public import Solution
public import FactorEquations
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]

/-- Explicit finite determinant equations and inequations of one summand;
the formula does not refer to representability of its direct sum. -/
def equationFeatures (f:F→+*K)(r:Submodule F V→ℕ):Set (RowFeature K V (r ⊤)):=
  {x|∃A:V→ₛₗ[f](Fin (r ⊤)→K),
    (∀v:Fin (r ⊤)→V,(factorTestMatrix A v).det≠0 ↔ r (span F (range v))=r ⊤) ∧
    x=rowFeature A}

def equationSignatures (f:F→+*K)(r:Submodule F V→ℕ):
    Finset (Submodule K (RowFeature K V (r ⊤))) :=
  linearComponents (K:=K) (equationFeatures f r)

def EquationSignatureCompatible (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ):Prop :=
  ∃L∈equationSignatures f r,∃M∈equationSignatures f s,∀v:BasisTest r s,
    ∃x∈L,∃y∈M,mixedForm v.val x y≠0

theorem equationSignatures_eq (f:F→+*K)(r:Submodule F V→ℕ)(hr:QRank r):
    equationSignatures f r=signatures f r := by
  unfold equationSignatures signatures
  rw [factorFeatures_finite_equations r hr]
  rfl

theorem equationSignature_iff (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (hr:QRank r)(hs:QRank s):
    EquationSignatureCompatible f r s ↔ SignatureCompatible f r s := by
  unfold EquationSignatureCompatible SignatureCompatible
  rw [equationSignatures_eq f r hr,equationSignatures_eq f s hs]

variable [hFiniteF:Fintype F]
variable {E1 E2:Type*}[hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]

/-- Gluesing-Luerssen--Jany, Open Problem 3.10(a): exact characterization of
representability of the direct sum, using finite independent-factor
determinant-signature families and only bilinear tests between their spans. -/
theorem gluesing_luerssen_jany_direct_sum_explicit_characterization
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    FiniteSourceRep r s ↔
      EquationSignatureCompatible (algebraMap F (AlgebraicClosure F)) r s :=
  (gluesing_luerssen_jany_direct_sum_characterization r s hr hs).trans
    (equationSignature_iff _ r s hr hs).symm

/-- Exact companion criterion for every specified representation field. -/
theorem source_matrix_explicit_signature_iff (f:F→+*K)
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    SourceMatrixRep f r s ↔ EquationSignatureCompatible f r s :=
  (source_matrix_signature_iff f r s hr hs).trans (equationSignature_iff f r s hr hs).symm

#print axioms gluesing_luerssen_jany_direct_sum_explicit_characterization
#print axioms source_matrix_explicit_signature_iff
end
end QDirectSum
