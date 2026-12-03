module
/- Derived, with modifications, from the Omega Institute trureturing, Apache-2.0, pinned 421806efbc64ae57be75f35f051c07e8327d8b36. See THIRD_PARTY.md. -/
public import OmegaImports

@[expose] public section
namespace D5.S3.Quantum.Information.PartialTraceMutualInformation

open scoped BigOperators ComplexOrder Kronecker Matrix
open scoped MatrixOrder

noncomputable def partialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

noncomputable def partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

theorem partialTraceLeft_add {A B : Type*} [Fintype A]
    (x y : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (x + y) = partialTraceLeft x + partialTraceLeft y := by
  ext b d
  simp [partialTraceLeft, Finset.sum_add_distrib]

theorem partialTraceRight_add {A B : Type*} [Fintype B]
    (x y : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (x + y) = partialTraceRight x + partialTraceRight y := by
  ext a c
  simp [partialTraceRight, Finset.sum_add_distrib]

theorem partialTraceLeft_kronecker {A B : Type*} [Fintype A]
    (x : Matrix A A ℂ) (y : Matrix B B ℂ) :
    partialTraceLeft (Matrix.kronecker x y) = Matrix.trace x • y := by
  ext b d
  simp [partialTraceLeft, Matrix.trace, Finset.mul_sum, mul_comm]

theorem partialTraceRight_kronecker {A B : Type*} [Fintype B]
    (x : Matrix A A ℂ) (y : Matrix B B ℂ) :
    partialTraceRight (Matrix.kronecker x y) = Matrix.trace y • x := by
  ext a c
  simp [partialTraceRight, Matrix.trace, Finset.mul_sum, mul_comm]

theorem trace_partialTraceLeft {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (partialTraceLeft joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft]
  exact (Fintype.sum_prod_type_right fun p : A × B => joint p p).symm

theorem trace_partialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (partialTraceRight joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight]
  exact (Fintype.sum_prod_type fun p : A × B => joint p p).symm


end D5.S3.Quantum.Information.PartialTraceMutualInformation
