module
public import SharpDistance

@[expose] public section
open Matrix Finset
open scoped Kronecker ComplexConjugate ComplexOrder BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section

/-- The usual equivalent matrix notion, in exactly the finite-PSD-product form
used by the Omega Institute's released Gurvits–Barnum formalization. -/
def mixedProducts {m n : ℕ} (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Matrix (Fin m) (Fin m) ℂ) (B : Fin k → Matrix (Fin n) (Fin n) ℂ),
  (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧ X= ∑ i, A i ⊗ₖ B i

theorem spectral_entry {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℂ} (h : A.IsHermitian) (p q : K) :
    A p q = ∑ i, (h.eigenvalues i:ℂ) * (h.eigenvectorUnitary : Matrix K K ℂ) p i *
        conj ((h.eigenvectorUnitary : Matrix K K ℂ) q i) := by
  conv_lhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  apply sum_congr rfl; intro i _
  simp [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm]

theorem mixedProducts_imp_separable {m n : ℕ}
    {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hx : mixedProducts X) : Separable X := by
  obtain ⟨k,A,B,hAB,rfl⟩ := hx
  let I := Fin k × (Fin m × Fin n)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let ha := fun i => (hAB i).1
  let hb := fun i => (hAB i).2
  let w : I → ℝ := fun s => (ha s.1).1.eigenvalues s.2.1 * (hb s.1).1.eigenvalues s.2.2
  let x : I → Fin m → ℂ := fun s p => ((ha s.1).1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) p s.2.1
  let y : I → Fin n → ℂ := fun s p => ((hb s.1).1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) p s.2.2
  refine ⟨Fintype.card I,w ∘ e,x ∘ e,y ∘ e,fun i =>
    mul_nonneg ((ha _).eigenvalues_nonneg _) ((hb _).eigenvalues_nonneg _),?_⟩
  change (∑ i : Fin k, A i ⊗ₖ B i) = ∑ s : Fin (Fintype.card I), (fun q : I => w q • prodRay (x q) (y q)) (e s)
  rw [e.sum_comp (fun q : I => w q • prodRay (x q) (y q))]
  ext ⟨p,r⟩ ⟨q,s⟩
  simp only [I,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.kronecker_apply,
    Matrix.smul_apply,prodRay,vecMulVec,prodKet,Pi.star_apply,star_mul,starRingEnd_apply]
  apply sum_congr rfl; intro i _
  rw [spectral_entry (ha i).1,spectral_entry (hb i).1]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro l _
  simp [w,x,y,Algebra.smul_def]
  ring

#print axioms mixedProducts_imp_separable
end
end PPTBoundary
