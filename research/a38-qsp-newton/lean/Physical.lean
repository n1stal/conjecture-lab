module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

@[expose] public section
open scoped Matrix
open Matrix
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
noncomputable section

/-- Actual SU(2) matrices in the source's signal/phase convention. -/
def Rz (a:ℝ) : M2 := !![(Real.cos a : ℂ)+Complex.I*(Real.sin a : ℂ), 0;
                          0, (Real.cos a : ℂ)-Complex.I*(Real.sin a : ℂ)]

def Ry (a:ℝ) : M2 := !![(Real.cos a : ℂ), (Real.sin a : ℂ);
                          -(Real.sin a : ℂ), (Real.cos a : ℂ)]

def W (θ:ℝ) : M2 := !![(Real.cos θ : ℂ), Complex.I*(Real.sin θ : ℂ);
                        Complex.I*(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- Palindromic even-degree symmetric QSP: source phases
(φ_m,...,φ_1,2φ_0,φ_1,...,φ_m). -/
def half : (m:ℕ) → ℝ → (ℕ → ℝ) → M2
  | 0, _, _ => 1
  | m+1, θ, φ => Rz (φ (m+1)) * W θ * half m θ φ

def qsp (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) : M2 :=
  half m θ φ * Rz (2*φ 0) * (half m θ φ)ᵀ

def response (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) : ℝ :=
  (qsp m θ φ 0 0).im

@[simp] theorem Rz_transpose (a:ℝ) : (Rz a)ᵀ=Rz a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]

@[simp] theorem W_transpose (a:ℝ) : (W a)ᵀ=W a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W]

@[simp] theorem Rz_zero : Rz 0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.one_apply]

@[simp] theorem Ry_zero : Ry 0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ry, Matrix.one_apply]

@[simp] theorem W_zero : W 0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.one_apply]

theorem Rz_add (a b:ℝ) : Rz a * Rz b = Rz (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem Ry_add (a b:ℝ) : Ry a * Ry b = Ry (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ry, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem W_add (a b:ℝ) : W a * W b = W (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem qsp_zero (θ:ℝ) (φ:ℕ→ℝ) :
    qsp 0 θ φ = Rz (2*φ 0) := by simp [qsp, half]

theorem qsp_succ (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) :
    qsp (m+1) θ φ = Rz (φ (m+1)) * W θ * qsp m θ φ * W θ * Rz (φ (m+1)) := by
  simp only [qsp, half, Matrix.transpose_mul, Rz_transpose, W_transpose]
  simp only [mul_assoc]

structure Coord where
  a : ℝ
  b : ℝ
  c : ℝ

def coordMat (v:Coord) : M2 :=
  !![(v.a : ℂ)+Complex.I*(v.b : ℂ), Complex.I*(v.c : ℂ);
      Complex.I*(v.c : ℂ), (v.a : ℂ)-Complex.I*(v.b : ℂ)]

def pushW (θ:ℝ) (v:Coord) : Coord :=
  ⟨Real.cos (2*θ)*v.a-Real.sin (2*θ)*v.c, v.b,
   Real.sin (2*θ)*v.a+Real.cos (2*θ)*v.c⟩

def pushZ (a:ℝ) (v:Coord) : Coord :=
  ⟨Real.cos (2*a)*v.a-Real.sin (2*a)*v.b,
   Real.sin (2*a)*v.a+Real.cos (2*a)*v.b, v.c⟩

def state : (m:ℕ) → ℝ → (ℕ→ℝ) → Coord
  | 0, _, φ => ⟨Real.cos (2*φ 0), Real.sin (2*φ 0), 0⟩
  | m+1, θ, φ => pushZ (φ (m+1)) (pushW θ (state m θ φ))

theorem mat_pushW (θ:ℝ) (v:Coord) :
    W θ * coordMat v * W θ = coordMat (pushW θ v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W, coordMat, pushW, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ, congrArg (fun t:ℝ=>t*v.a) (Real.sin_sq_add_cos_sq θ),
      congrArg (fun t:ℝ=>t*v.b) (Real.sin_sq_add_cos_sq θ), congrArg (fun t:ℝ=>t*v.c) (Real.sin_sq_add_cos_sq θ)]

theorem mat_pushZ (a:ℝ) (v:Coord) :
    Rz a * coordMat v * Rz a = coordMat (pushZ a v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rz, coordMat, pushZ, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    nlinarith [Real.sin_sq_add_cos_sq a, congrArg (fun t:ℝ=>t*v.a) (Real.sin_sq_add_cos_sq a),
      congrArg (fun t:ℝ=>t*v.b) (Real.sin_sq_add_cos_sq a), congrArg (fun t:ℝ=>t*v.c) (Real.sin_sq_add_cos_sq a)]

theorem state_physical (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) :
    qsp m θ φ = coordMat (state m θ φ) := by
  induction m with
  | zero => simp [state, Rz, coordMat]
  | succ m ih =>
    rw [qsp_succ, ih, state, ← mat_pushZ, ← mat_pushW]
    simp only [mul_assoc]

theorem response_state (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) :
    response m θ φ = (state m θ φ).b := by
  simp [response, state_physical, coordMat, Complex.mul_im]

def coordNormSq (v:Coord) : ℝ := v.a^2+v.b^2+v.c^2

theorem pushW_norm (θ:ℝ) (v:Coord) : coordNormSq (pushW θ v)=coordNormSq v := by
  simp only [coordNormSq, pushW]
  linear_combination (v.a^2+v.c^2) * (Real.sin_sq_add_cos_sq (2*θ))

theorem pushZ_norm (a:ℝ) (v:Coord) : coordNormSq (pushZ a v)=coordNormSq v := by
  simp only [coordNormSq, pushZ]
  linear_combination (v.a^2+v.b^2) * (Real.sin_sq_add_cos_sq (2*a))

theorem state_norm (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) :
    coordNormSq (state m θ φ)=1 := by
  induction m with
  | zero => simp only [state, coordNormSq]; nlinarith [Real.sin_sq_add_cos_sq (2*φ 0)]
  | succ m ih => rw [state,pushZ_norm,pushW_norm,ih]

theorem response_abs_le_one (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) : |response m θ φ| ≤ 1 := by
  rw [response_state, abs_le]
  have h:=state_norm m θ φ
  simp only [coordNormSq] at h
  constructor <;> nlinarith [sq_nonneg (state m θ φ).a, sq_nonneg (state m θ φ).c]

theorem state_zero (m:ℕ) (θ:ℝ) :
    state m θ (fun _=>0)=⟨Real.cos (2*(m:ℝ)*θ),0,Real.sin (2*(m:ℝ)*θ)⟩ := by
  induction m with
  | zero => simp [state]
  | succ m ih =>
    rw [state,ih]
    have h : 2*((m+1:ℕ):ℝ)*θ = 2*θ + 2*(m:ℝ)*θ := by push_cast; ring
    rw [h, Real.cos_add, Real.sin_add]
    simp [pushW,pushZ]

theorem response_zero (m:ℕ) (θ:ℝ) : response m θ (fun _=>0)=0 := by
  rw [response_state,state_zero]

#print axioms state_physical
#print axioms response_abs_le_one
end
end A38
