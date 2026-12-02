module
public import CanonicalComponents
public import AlgebraicClosureBridge
public import MatrixFidelity
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]

/-- Canonical finite linear signature family of one rank function over K. -/
def signatures (f:F→+*K)(r:Submodule F V→ℕ):
    Finset (Submodule K (RowFeature K V (r ⊤))):=
  linearComponents (K:=K) (factorFeatures f r)

def SignatureCompatible (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ):Prop :=
  ∃L∈signatures f r,∃M∈signatures f s,∀v:BasisTest r s,
    ∃x∈L,∃y∈M,mixedForm v.val x y≠0

theorem direct_rep_signature_iff (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (hr:QRank r)(hs:QRank s):
    DirectRep f r s ↔ SignatureCompatible f r s :=
  direct_rep_component_iff f r s hr hs _ _
    (linearComponents_spec (K:=K) (factorFeatures f r)).1
    (linearComponents_spec (K:=K) (factorFeatures f s)).1

variable [hFiniteF:Fintype F]

/-- The source question about some finite extension is answered by linear
compatibility of two finite canonical signature families, each computed
separately from one summand over the fixed algebraic closure. -/
theorem gluesing_luerssen_jany_3_10a
    (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)(hr:QRank r)(hs:QRank s):
    FiniteExtensionRep r s ↔
      SignatureCompatible (algebraMap F (AlgebraicClosure F)) r s :=
  (finiteExtensionRep_iff_algClosure r s).trans (direct_rep_signature_iff _ r s hr hs)

variable {E1 E2:Type*}[hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]

/-- The same characterization for actual source matrices, over any specified
common representation field. -/
theorem source_matrix_signature_iff (f:F→+*K)
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    SourceMatrixRep f r s ↔ SignatureCompatible f r s :=
  (sourceMatrixRep_iff (f:=f) r s).trans (direct_rep_signature_iff f r s hr hs)

def FiniteSourceRep (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ):Prop :=
  ∃ (K:Type u) (hK:Field K), letI : Field K:=hK
    Finite K ∧ ∃ f:F→+*K,SourceMatrixRep f r s

theorem gluesing_luerssen_jany_direct_sum_characterization
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    FiniteSourceRep r s ↔ SignatureCompatible (algebraMap F (AlgebraicClosure F)) r s := by
  rw [←gluesing_luerssen_jany_3_10a r s hr hs]
  constructor
  · rintro ⟨K,hK,hfin,f,hRep⟩
    let : Field K:=hK
    exact ⟨K,hK,hfin,f,(sourceMatrixRep_iff (f:=f) r s).mp hRep⟩
  · rintro ⟨K,hK,hfin,f,hRep⟩
    let : Field K:=hK
    exact ⟨K,hK,hfin,f,(sourceMatrixRep_iff (f:=f) r s).mpr hRep⟩

#print axioms gluesing_luerssen_jany_3_10a
#print axioms source_matrix_signature_iff
#print axioms gluesing_luerssen_jany_direct_sum_characterization
end
end QDirectSum
