import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology

namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Sq (n : Type*) := Matrix n n ℂ

def rd (a : n → ℝ) : Sq n := Matrix.diagonal fun i => (a i : ℂ)

def rt (A : Sq n) : ℝ := A.trace.re

@[simp] lemma rd_apply (a : n → ℝ) (i : n) : rd a i i = (a i : ℂ) := by
  simp [rd]

@[simp] lemma rd_mul (a : n → ℝ) (A : Sq n) (i j : n) :
    (rd a * A) i j = (a i : ℂ) * A i j := by simp [rd,Matrix.diagonal_mul]

@[simp] lemma mul_rd (a : n → ℝ) (A : Sq n) (i j : n) :
    (A * rd a) i j = A i j * (a j : ℂ) := by simp [rd,Matrix.mul_diagonal]

@[simp] lemma rt_add (A B : Sq n) : rt (A + B) = rt A + rt B := by
  simp [rt, Matrix.trace_add]

@[simp] lemma rt_sub (A B : Sq n) : rt (A - B) = rt A - rt B := by
  simp [rt, Matrix.trace_sub]

@[simp] lemma rt_smul (r : ℝ) (A : Sq n) : rt (r • A) = r * rt A := by
  simp [rt,Matrix.trace_smul,Complex.real_smul]

@[simp] lemma rt_rd_mul (a : n → ℝ) (A : Sq n) :
    rt (rd a * A) = ∑ i, a i * (A i i).re := by
  simp [rt, Matrix.trace, Complex.re_sum, Complex.mul_re]

@[simp] lemma rt_rd (a : n → ℝ) : rt (rd a) = ∑ i,a i := by
  simp [rt, rd, Matrix.trace_diagonal, Complex.re_sum]

lemma rt_mul_comm (A B : Sq n) : rt (A*B) = rt (B*A) := by
  unfold rt
  rw [Matrix.trace_mul_comm]

lemma rt_rotate (A B C : Sq n) : rt (A*B*C) = rt (B*C*A) := by
  rw [Matrix.mul_assoc,rt_mul_comm]

lemma rt_conj (U : Sq n) (hU : Uᴴ*U = 1) (A : Sq n) :
    rt (U*A*Uᴴ) = rt A := by
  rw [rt_mul_comm,← Matrix.mul_assoc,hU,one_mul]

@[simp] lemma rd_add (a b : n → ℝ) : rd (a+b) = rd a + rd b := by
  simp [rd, ← Matrix.diagonal_add, Function.comp_def]

@[simp] lemma rd_smul (r : ℝ) (a : n→ℝ) : rd (r • a) = r • rd a := by
  ext i j
  by_cases h : i=j <;> simp [rd, Matrix.diagonal,Matrix.smul_apply,h,Complex.real_smul]

@[simp] lemma rd_const_one : (rd (fun _ : n => 1)) = 1 := by
  simp [rd,Matrix.diagonal_one]

structure QSpec (A : Sq n) where
  val : n → ℝ
  U : Sq n
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  eqn : A = U * rd val * Uᴴ

def canonical {A : Sq n} (h : A.IsHermitian) : QSpec A where
  val := h.eigenvalues
  U := h.eigenvectorUnitary.val
  left := by simpa only [← Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self h.eigenvectorUnitary
  right := by simpa only [← Matrix.star_eq_conjTranspose,Unitary.coe_star] using Unitary.coe_mul_star_self h.eigenvectorUnitary
  eqn := by simpa [rd,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,RCLike.ofReal,Function.comp_def] using h.spectral_theorem

lemma QSpec.mul_U {A : Sq n} (s : QSpec A) : A * s.U = s.U * rd s.val := by
  rw (occs := .pos [1]) [s.eqn]
  rw [Matrix.mul_assoc (s.U * _),s.left,mul_one]

lemma QSpec.UH_mul {A : Sq n} (s : QSpec A) : s.Uᴴ * A = rd s.val * s.Uᴴ := by
  calc
    s.Uᴴ*A = s.Uᴴ*(s.U*rd s.val*s.Uᴴ) := congrArg (fun Z => s.Uᴴ*Z) s.eqn
    _ = rd s.val*s.Uᴴ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul]

lemma QSpec.conj_diag {A : Sq n} (s : QSpec A) : s.Uᴴ*A*s.U = rd s.val := by
  rw [s.UH_mul,Matrix.mul_assoc,s.left,mul_one]

lemma QSpec.rt_eq {A : Sq n} (s : QSpec A) : rt A = ∑ i,s.val i := by
  rw (occs := .pos [1]) [s.eqn]
  rw [rt_conj _ s.left,rt_rd]

def QSpec.map {A : Sq n} (s : QSpec A) (f : ℝ → ℝ) : Sq n :=
  s.U * rd (f ∘ s.val) * s.Uᴴ

lemma QSpec.map_eq {A : Sq n} (s t : QSpec A) (f : ℝ → ℝ) : s.map f = t.map f := by
  let W := t.Uᴴ * s.U
  have hw : rd t.val * W = W * rd s.val := by
    dsimp [W]
    rw [← Matrix.mul_assoc,← t.UH_mul,Matrix.mul_assoc,s.mul_U,← Matrix.mul_assoc]
  have hf : rd (f ∘ t.val) * W = W * rd (f ∘ s.val) := by
    ext i j
    simp only [rd_mul,mul_rd,Function.comp_apply]
    have he := congrArg (fun M : Sq n => M i j) hw
    simp only [rd_mul,mul_rd] at he
    by_cases hwij : W i j = 0
    · simp [hwij]
    · have hv : t.val i = s.val j := by
        apply Complex.ofReal_injective
        apply mul_right_cancel₀ hwij
        rw [he,mul_comm]
      rw [hv,mul_comm]
  have hh : t.U * W = s.U := by
    dsimp [W]
    rw [← Matrix.mul_assoc,t.right,one_mul]
  have hh' : W*s.Uᴴ = t.Uᴴ := by
    dsimp [W]
    rw [Matrix.mul_assoc,s.right,mul_one]
  calc
    s.map f = (t.U*W) * rd (f∘s.val) * s.Uᴴ := by rw [hh]; rfl
    _ = t.U*(W*rd (f∘s.val))*s.Uᴴ := by rw [Matrix.mul_assoc t.U]
    _ = t.U*rd (f∘t.val)*(W*s.Uᴴ) := by rw [← hf]; simp only [Matrix.mul_assoc]
    _ = t.map f := by rw [hh']; rfl

def entropyQ {A : Sq n} (s : QSpec A) : ℝ := ∑ i, Real.negMulLog (s.val i)

lemma entropyQ_eq_map {A : Sq n} (s : QSpec A) :
    entropyQ s = rt (s.map Real.negMulLog) := by
  rw [QSpec.map,rt_conj _ s.left,rt_rd]
  rfl

lemma entropyQ_eq {A : Sq n} (s t : QSpec A) : entropyQ s = entropyQ t := by
  rw [entropyQ_eq_map s,entropyQ_eq_map t,s.map_eq t]

def S {A : Sq n} (h : A.IsHermitian) : ℝ := entropyQ (canonical h)

lemma canonical_pos {A : Sq n} (h : A.PosDef) (i : n) :
    0 < (canonical h.isHermitian).val i := h.eigenvalues_pos i

lemma canonical_nonneg {A : Sq n} (h : A.PosSemidef) (i : n) :
    0 ≤ (canonical h.isHermitian).val i := h.eigenvalues_nonneg i

def QSpec.shift {A : Sq n} (s : QSpec A) (r : ℝ) :
    QSpec (A + r • (1 : Sq n)) where
  val := s.val + fun _ => r
  U := s.U
  left := s.left
  right := s.right
  eqn := by
    have h : rd (fun _ : n => r) = r • (1 : Sq n) := by
      ext i j
      by_cases he : i=j <;> simp [rd, Matrix.diagonal, Matrix.one_apply,he,Complex.real_smul]
    rw [rd_add,h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,s.right,← s.eqn]

def QSpec.unitConj {A : Sq n} (s : QSpec A) (T : Sq n)
    (hL : Tᴴ*T = 1) (hR : T*Tᴴ = 1) : QSpec (T*A*Tᴴ) where
  val := s.val
  U := T*s.U
  left := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,hL,one_mul,s.left]
  right := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc T,← Matrix.mul_assoc s.U,s.right,one_mul,hR]
  eqn := by
    rw (occs := .pos [1]) [s.eqn]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

#print axioms QSpec.map_eq
#print axioms entropyQ_eq
end
end SpinEntropy
