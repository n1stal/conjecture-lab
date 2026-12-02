module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
@[expose] public section
namespace PureMulti
open Matrix

variable {K : Type*} [Field K]

def bracket (a b c : Fin 3 → K) : K :=
  (Matrix.of ![a,b,c]).det

theorem bracket_formula (a b c : Fin 3 → K) :
  bracket a b c = a 0*b 1*c 2 + a 1*b 2*c 0 + a 2*b 0*c 1
      - a 2*b 1*c 0 - a 1*b 0*c 2 - a 0*b 2*c 1 := by
  simp [bracket, Matrix.det_fin_three]
  ring

theorem bracket_vecMul (A : Matrix (Fin 3) (Fin 3) K) (a b c : Fin 3 → K) :
    bracket (a ᵥ* A) (b ᵥ* A) (c ᵥ* A) = bracket a b c * A.det := by
  unfold bracket
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem bracket_scale (a b c : Fin 3 → K) (p q r : K) :
    bracket (fun i => p*a i) (fun i => q*b i) (fun i => r*c i) =
      p*q*r*bracket a b c := by
  rw [bracket_formula, bracket_formula]
  ring

/-- Pappus in the affine chart with the three basis points normalized.
Only the incidences and five nonzero coordinates used by the proof enter. -/
theorem pappus_standard
    (a c e h : K) (w : Fin 3 → K)
    (h1 : bracket ![(0:K),1,0] ![c,1,h] w = 0)
    (h2 : bracket ![a,1,0] ![c,1,e] w = 0) :
    bracket ![(0:K),1,e] ![a,1,h] w = 0 := by
  simp only [bracket_formula, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at *
  linear_combination h1 - h2

theorem pappus_chart {z : Fin 9 → Fin 3 → K}
    (hz0 : z 0 = ![1,0,0]) (hz1 : z 1 = ![0,1,0]) (hz3 : z 3 = ![0,0,1])
    (hzs : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → z i 1 = 1)
    (h012 : bracket (z 0) (z 1) (z 2) = 0)
    (h345 : bracket (z 3) (z 4) (z 5) = 0)
    (h046 : bracket (z 0) (z 4) (z 6) = 0)
    (h136 : bracket (z 1) (z 3) (z 6) = 0)
    (h057 : bracket (z 0) (z 5) (z 7) = 0)
    (h237 : bracket (z 2) (z 3) (z 7) = 0)
    (h158 : bracket (z 1) (z 5) (z 8) = 0)
    (h248 : bracket (z 2) (z 4) (z 8) = 0) :
    bracket (z 6) (z 7) (z 8) = 0 := by
  have hs2 := hzs 2 (by decide) (by decide)
  have hs4 := hzs 4 (by decide) (by decide)
  have hs5 := hzs 5 (by decide) (by decide)
  have hs6 := hzs 6 (by decide) (by decide)
  have hs7 := hzs 7 (by decide) (by decide)
  have h2 : z 2 2 = 0 := by
    simpa [bracket_formula, hz0, hz1] using h012
  have h45 : z 4 0 = z 5 0 := by
    simp [bracket_formula, hz3, hs4, hs5] at h345
    linear_combination h345
  have h46 : z 6 2 = z 4 2 := by
    simp [bracket_formula, hz0, hs4, hs6] at h046
    linear_combination h046
  have h6 : z 6 0 = 0 := by
    simpa [bracket_formula, hz1, hz3] using h136
  have h57 : z 7 2 = z 5 2 := by
    simp [bracket_formula, hz0, hs5, hs7] at h057
    linear_combination h057
  have h27 : z 7 0 = z 2 0 := by
    simp [bracket_formula, hz3, hs2, hs7] at h237
    linear_combination h237
  have f2 : z 2 = ![z 2 0,1,0] := by
    funext i; fin_cases i <;> simp [hs2,h2]
  have f4 : z 4 = ![z 4 0,1,z 4 2] := by
    funext i; fin_cases i <;> simp [hs4]
  have f5 : z 5 = ![z 4 0,1,z 5 2] := by
    funext i; fin_cases i <;> simp [hs5,h45]
  have f6 : z 6 = ![0,1,z 4 2] := by
    funext i; fin_cases i <;> simp [hs6,h6,h46]
  have f7 : z 7 = ![z 2 0,1,z 5 2] := by
    funext i; fin_cases i <;> simp [hs7,h27,h57]
  rw [hz1, f5] at h158
  rw [f2, f4] at h248
  rw [f6,f7]
  exact pappus_standard (z 2 0) (z 4 0) (z 4 2) (z 5 2) (z 8) h158 h248

/-- The eight lines of non-Pappus force the ninth line, over any field. -/
theorem pappus_incidence {x : Fin 9 → Fin 3 → K}
    (hgood : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → bracket (x 0) (x i) (x 3) ≠ 0)
    (h012 : bracket (x 0) (x 1) (x 2) = 0)
    (h345 : bracket (x 3) (x 4) (x 5) = 0)
    (h046 : bracket (x 0) (x 4) (x 6) = 0)
    (h136 : bracket (x 1) (x 3) (x 6) = 0)
    (h057 : bracket (x 0) (x 5) (x 7) = 0)
    (h237 : bracket (x 2) (x 3) (x 7) = 0)
    (h158 : bracket (x 1) (x 5) (x 8) = 0)
    (h248 : bracket (x 2) (x 4) (x 8) = 0) :
    bracket (x 6) (x 7) (x 8) = 0 := by
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![x 0, x 1, x 3]
  have hA : A.det ≠ 0 := hgood 1 (by decide) (by decide)
  have hAI : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)
  have hI : A⁻¹.det ≠ 0 := by
    have h := congrArg Matrix.det hAI
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  let y : Fin 9 → Fin 3 → K := fun i => x i ᵥ* A⁻¹
  have hy0 : y 0 = ![1,0,0] := by
    funext j; have h := congrFun (congrFun hAI 0) j
    change y 0 j = (1 : Matrix (Fin 3) (Fin 3) K) 0 j at h
    fin_cases j <;> simpa [Matrix.one_apply] using h
  have hy1 : y 1 = ![0,1,0] := by
    funext j; have h := congrFun (congrFun hAI 1) j
    change y 1 j = (1 : Matrix (Fin 3) (Fin 3) K) 1 j at h
    fin_cases j <;> simpa [Matrix.one_apply] using h
  have hy3 : y 3 = ![0,0,1] := by
    funext j; have h := congrFun (congrFun hAI 2) j
    change y 3 j = (1 : Matrix (Fin 3) (Fin 3) K) 2 j at h
    fin_cases j <;> simpa [Matrix.one_apply] using h
  have hy : ∀ i j k, bracket (y i) (y j) (y k) = bracket (x i) (x j) (x k) * A⁻¹.det :=
    fun i j k => bracket_vecMul A⁻¹ (x i) (x j) (x k)
  have hys : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → y i 1 ≠ 0 := by
    intro i hi hj
    have h := mul_ne_zero (hgood i hi hj) hI
    rw [← hy, hy0, hy3, bracket_formula] at h
    simpa using h
  let q : Fin 9 → K := fun i => if i=0 ∨ i=3 then 1 else (y i 1)⁻¹
  have hq : ∀ i, q i ≠ 0 := by
    intro i
    by_cases h : i=0 ∨ i=3
    · simp [q,h]
    · have hh := not_or.mp h
      simp [q,hh.1,hh.2,hys i hh.1 hh.2]
  let z : Fin 9 → Fin 3 → K := fun i j => q i * y i j
  have hz0 : z 0 = ![1,0,0] := by funext j; simp [z,q,hy0]
  have hz1 : z 1 = ![0,1,0] := by
    funext j
    have : y 1 1 = 1 := by simp [hy1]
    simp [z,q,this,hy1]
  have hz3 : z 3 = ![0,0,1] := by funext j; simp [z,q,hy3]
  have hzs : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → z i 1 = 1 := by
    intro i hi hj
    simp [z,q,hi,hj,hys i hi hj]
  have hzero : ∀ i j k, bracket (z i) (z j) (z k) = 0 ↔ bracket (x i) (x j) (x k) = 0 := by
    intro i j k
    change bracket (fun l => q i*y i l) (fun l => q j*y j l) (fun l => q k*y k l) = 0 ↔ _
    rw [bracket_scale,hy]
    simp [mul_eq_zero,hq,hA]
  exact (hzero 6 7 8).mp (pappus_chart hz0 hz1 hz3 hzs
    ((hzero 0 1 2).mpr h012) ((hzero 3 4 5).mpr h345)
    ((hzero 0 4 6).mpr h046) ((hzero 1 3 6).mpr h136)
    ((hzero 0 5 7).mpr h057) ((hzero 2 3 7).mpr h237)
    ((hzero 1 5 8).mpr h158) ((hzero 2 4 8).mpr h248))

#print axioms pappus_incidence

end PureMulti
