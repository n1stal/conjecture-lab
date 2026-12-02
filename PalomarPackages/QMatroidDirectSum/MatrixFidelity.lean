module
public import DirectCriterion
public import FreeMatrixFidelity
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {E E1 E2:Type*}[hFiniteE:Fintype E][hDecE:DecidableEq E]
variable [hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]
variable {f:F→+*K}{n:ℕ}

def matrixColumns (L:(E→F)→ₛₗ[f](Fin n→K)):E→Fin n→K:=
  fun e=>L (Pi.single e 1)

theorem semilinear_matrix_columns (L:(E→F)→ₛₗ[f](Fin n→K)):
    factorSemilinear f (matrixColumns L)=L := by
  classical
  ext x i
  have hx:x=∑e:E,x e • Pi.single e 1:=by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  have hh:=congrArg L hx
  rw [map_sum] at hh
  simp only [map_smulₛₗ] at hh
  have hhi:=congrFun hh i
  rw [Finset.sum_apply] at hhi
  change (∑e:E,matrixColumns L e i*f (x e))=L x i
  rw [hhi]
  simp [matrixColumns,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem semilinear_rep_rank (L:(E→F)→ₛₗ[f](Fin n→K))(U:Submodule F (E→F)):
    dim (semilinearImage L U)=representedRank f (matrixColumns L) U:=by
  calc
    _ = dim (semilinearImage (factorSemilinear f (matrixColumns L)) U) := by rw [semilinear_matrix_columns]
    _ = _ := rfl

variable [hFiniteF:Fintype F]

/-- Actual source matrix representation of the direct sum, using the
ordinary coordinate space on the disjoint union of ground bases. -/
def SourceMatrixRep (f:F→+*K)(r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ):Prop :=
  ∃n:ℕ,∃A:E1⊕E2→Fin n→K,
    ∀U:Submodule F ((E1→F)×(E2→F)),
      representedRank f A (U.comap inputSplit.toLinearMap)=directRank r s U

theorem split_image_rank (A:(E1⊕E2→F)→ₛₗ[f](Fin n→K))
    (U:Submodule F ((E1→F)×(E2→F))):
    semilinearImage (A.comp inputSplit.symm.toLinearMap) U =
      semilinearImage A (U.comap inputSplit.toLinearMap) := by
  unfold semilinearImage
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨inputSplit.symm v,?_,rfl⟩
    change inputSplit (inputSplit.symm v)∈U
    simpa
  · rintro ⟨v,hv,rfl⟩
    refine ⟨inputSplit v,hv,?_⟩
    change A (inputSplit.symm (inputSplit v))=A v
    simp

theorem sourceMatrixRep_iff (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ):
    SourceMatrixRep f r s ↔ DirectRep f r s := by
  constructor
  · rintro ⟨n,A,hA⟩
    refine ⟨n,(factorSemilinear f A).comp inputSplit.symm.toLinearMap,?_⟩
    intro U
    rw [split_image_rank]
    exact hA U
  · rintro ⟨n,L,hL⟩
    let A:=L.comp inputSplit.toLinearMap
    refine ⟨n,matrixColumns A,?_⟩
    intro U
    rw [←semilinear_rep_rank A,←split_image_rank]
    have hA:A.comp inputSplit.symm.toLinearMap=L:=by
      ext v i
      change L (inputSplit (inputSplit.symm v)) i=L v i
      simp
    rw [hA,hL]

#print axioms semilinear_matrix_columns
#print axioms sourceMatrixRep_iff
end
end QDirectSum
