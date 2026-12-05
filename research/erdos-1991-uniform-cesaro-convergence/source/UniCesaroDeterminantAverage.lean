module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Matrix
open scoped BigOperators Matrix Classical

/-- Generic finite-product weights, before determinant reweighting. -/
def baseTupleWeight {n M : ℕ} (q : Fin n→Fin M→ℝ) (σ : Fin n→Fin M) : ℝ :=
  ∏ i, q i (σ i)

def sampleRowMatrix {n M : ℕ} (r : Fin n→Fin M→Fin n→ℝ)
    (σ : Fin n→Fin M) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>r i (σ i) j

def avgRowMatrix {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (r : Fin n→Fin M→Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>∑ b, q i b*r i b j

theorem baseTupleWeight_nonneg {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (hq : ∀i b,0≤q i b) (σ : Fin n→Fin M) : 0≤baseTupleWeight q σ :=
  Finset.prod_nonneg (fun i _=>hq i (σ i))

theorem baseTupleWeight_pos {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (σ : Fin n→Fin M) (hσ : ∀ i,0<q i (σ i)) :
    0<baseTupleWeight q σ :=
  Finset.prod_pos (fun i _=>hσ i)

theorem baseTupleWeight_pos_of_pos {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (hq : ∀i b,0≤q i b) (σ : Fin n→Fin M)
    (h : 0<baseTupleWeight q σ) (i : Fin n) : 0<q i (σ i) := by
  by_contra hn
  have hz : q i (σ i)=0:=le_antisymm (le_of_not_gt hn) (hq _ _)
  have hzero : baseTupleWeight q σ=0:=Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact (ne_of_gt h) hzero

/-- Multilinearity in the rows gives the exact determinant of the mean
matrix as the weighted sum of all sampled determinants. -/
theorem det_avgRowMatrix {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (r : Fin n→Fin M→Fin n→ℝ) :
    (avgRowMatrix q r).det =
      ∑ σ : Fin n→Fin M, baseTupleWeight q σ*(sampleRowMatrix r σ).det := by
  let D : (Fin n→Fin n→ℝ) →ₘₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating (R:=ℝ) (n:=Fin n)).toMultilinearMap
  have hM : avgRowMatrix q r = fun i=>∑ b, q i b • r i b := by
    ext i j
    simp [avgRowMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change D (avgRowMatrix q r) = _
  rw [hM, D.map_sum (fun i b=>q i b • r i b)]
  apply Finset.sum_congr rfl
  intro σ _
  have hs := D.map_smul_univ (fun i=>q i (σ i)) (fun i=>r i (σ i))
  change D (fun i=>q i (σ i) • r i (σ i)) =
    (∏ i,q i (σ i))*D (fun i=>r i (σ i))
  simpa only [smul_eq_mul,RingHom.id_apply] using hs

/-- Determinant multilinearity also applies after replacement of a single
column by observed values, the exact Cramer numerator. -/
theorem cramer_avgRowMatrix {n M : ℕ} (q : Fin n→Fin M→ℝ)
    (r : Fin n→Fin M→Fin n→ℝ) (f : Fin M→ℝ) (k : Fin n) :
    Matrix.cramer (avgRowMatrix q r) (fun i=>∑ b,q i b*f b) k =
      ∑ σ : Fin n→Fin M, baseTupleWeight q σ*
        Matrix.cramer (sampleRowMatrix r σ) (fun i=>f (σ i)) k := by
  classical
  let r' : Fin n→Fin M→Fin n→ℝ := fun i b j=>if j=k then f b else r i b j
  have hm : (avgRowMatrix q r).updateCol k (fun i=>∑ b,q i b*f b) =
      avgRowMatrix q r' := by
    ext i j
    by_cases h:j=k
    · subst j
      simp [Matrix.updateCol_apply,r',avgRowMatrix]
    · simp [Matrix.updateCol_apply,r',avgRowMatrix,h]
  have hs (σ : Fin n→Fin M) :
      (sampleRowMatrix r σ).updateCol k (fun i=>f (σ i)) =
        sampleRowMatrix r' σ := by
    ext i j
    by_cases h:j=k <;> simp [Matrix.updateCol_apply,r',sampleRowMatrix,h]
  simp_rw [Matrix.cramer_apply,hm,hs]
  exact det_avgRowMatrix q r'

/-- The normalized Cramer vector is an exact solution for nonzero determinant. -/
theorem normalized_cramer_equation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n→ℝ) (hd:A.det≠0) (i : Fin n) :
    (∑ j,A i j*(Matrix.cramer A b j/A.det))=b i := by
  calc
    _ = (∑ j,A i j*Matrix.cramer A b j)/A.det := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (A.det*b i)/A.det := by
      congr 1
      have h := congrFun (Matrix.mulVec_cramer A b) i
      simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] using h
    _ = b i := by field_simp

#print axioms det_avgRowMatrix
#print axioms cramer_avgRowMatrix
end Erdos1991Cesaro.Uniform
