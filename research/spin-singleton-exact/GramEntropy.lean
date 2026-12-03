import TwirlEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Gram and physical density matrices have equal traces of every spectral function
    zero at zero. This uses singular-vector intertwining, not a dimension restriction. -/
theorem gram_spectral_sum (M : Matrix m n ℂ) (a : QSpec (Mᴴ*M)) (b : QSpec (M*Mᴴ))
    (f : ℝ→ℝ) (hf : f 0=0) :
    ∑ i,f (a.val i) = ∑ j,f (b.val j) := by
  let Y := b.Uᴴ*M*a.U
  have hYl : Yᴴ*Y=rd a.val := by
    calc
      Yᴴ*Y = a.Uᴴ*(Mᴴ*(b.U*b.Uᴴ)*M)*a.U := by
        simp only [Y,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = a.Uᴴ*(Mᴴ*M)*a.U := by rw [b.right,Matrix.mul_one]
      _ = rd a.val := a.conj_diag
  have hYr : Y*Yᴴ=rd b.val := by
    calc
      Y*Yᴴ = b.Uᴴ*(M*(a.U*a.Uᴴ)*Mᴴ)*b.U := by
        simp only [Y,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = b.Uᴴ*(M*Mᴴ)*b.U := by rw [a.right,Matrix.mul_one]
      _ = rd b.val := b.conj_diag
  have hRel : rd b.val*Y = Y*rd a.val := by rw [← hYl,← hYr,Matrix.mul_assoc]
  have hcol (i : n) : ∑ j,Complex.normSq (Y j i)=a.val i := by
    have h := congrArg (fun Z : Sq n => (Z i i).re) hYl
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.normSq_apply] using h
  have hrow (j : m) : ∑ i,Complex.normSq (Y j i)=b.val j := by
    have h := congrArg (fun Z : Sq m => (Z j j).re) hYr
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.normSq_apply] using h
  have hn (i : n) (j : m) (hy : Y j i ≠ 0) : a.val i=b.val j := by
    have h := congrArg (fun Z : Matrix m n ℂ => Z j i) hRel
    change (rd b.val*Y) j i = (Y*rd a.val) j i at h
    have h' : (b.val j:ℂ) * Y j i = Y j i * (a.val i:ℂ) := by
      simpa [rd,Matrix.diagonal_mul,Matrix.mul_diagonal] using h
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hy
    rw [h',mul_comm]
  let g (x : ℝ) := f x/x
  have hg (x : ℝ) : x*g x=f x := by
    by_cases hx : x=0
    · simp [hx,hf]
    · unfold g
      field_simp
  calc
    ∑ i,f (a.val i) = ∑ i,a.val i*g (a.val i) := by simp_rw [hg]
    _ = ∑ i,∑ j,Complex.normSq (Y j i)*g (a.val i) := by
      congr 1; ext i
      rw [← Finset.sum_mul,hcol]
    _ = ∑ j,∑ i,Complex.normSq (Y j i)*g (b.val j) := by
      rw [Finset.sum_comm]
      congr 1; ext j
      congr 1; ext i
      by_cases hy : Y j i=0
      · simp [hy]
      · rw [hn i j hy]
    _ = ∑ j,b.val j*g (b.val j) := by
      congr 1; ext j
      rw [← Finset.sum_mul,hrow]
    _ = ∑ j,f (b.val j) := by simp_rw [hg]

theorem gram_entropy (M : Matrix m n ℂ) :
    S (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian =
    S (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian := by
  apply gram_spectral_sum
  simp [Real.negMulLog]

def QSpec.diag (a : n→ℝ) : QSpec (rd a) where
  val := a
  U := 1
  left := by simp
  right := by simp
  eqn := by simp

lemma projector_eigenvalue {A : Sq n} (a : QSpec A) (c : ℝ)
    (h : A*A=c•A) (i : n) : a.val i=0 ∨ a.val i=c := by
  have h' : rd a.val*rd a.val = c•rd a.val := by
    calc
      rd a.val*rd a.val = (a.Uᴴ*A*a.U)*(a.Uᴴ*A*a.U) := by rw [a.conj_diag]
      _ = a.Uᴴ*(A*(a.U*a.Uᴴ)*A)*a.U := by simp only [Matrix.mul_assoc]
      _ = a.Uᴴ*(A*A)*a.U := by rw [a.right,Matrix.mul_one]
      _ = c•rd a.val := by rw [h,Matrix.mul_smul,Matrix.smul_mul,a.conj_diag]
  have h'' := congrArg (fun Z : Sq n => (Z i i).re) h'
  simp only [rd_mul,rd_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Matrix.smul_apply,Complex.real_smul] at h''
  rcases mul_eq_zero.mp (show a.val i*(a.val i-c)=0 by nlinarith) with h0|h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem halfProjector_entropy {A : Sq n} (a : QSpec A) (hmass : rt A=1)
    (h : A*A=(1/2:ℝ)•A) : entropyQ a=Real.log 2 := by
  have hi (i : n) : Real.negMulLog (a.val i) = a.val i*Real.log 2 := by
    rcases projector_eigenvalue a (1/2) h i with h0|h1
    · simp [h0,Real.negMulLog]
    · rw [h1,Real.negMulLog,one_div,Real.log_inv]
      ring
  simp only [entropyQ,hi,← Finset.sum_mul,← a.rt_eq,hmass,one_mul]

#print axioms gram_entropy
#print axioms halfProjector_entropy
end
end SpinEntropy
