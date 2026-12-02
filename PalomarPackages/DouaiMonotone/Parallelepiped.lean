module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev ZMat (D : Type*) := Matrix D D ℤ
abbrev ZVec (D : Type*) := D→ℤ
abbrev RVec (D : Type*) := D→ℝ

def castMat (A : ZMat D) : Matrix D D ℝ := A.map fun x=> (x:ℝ)
def castVec (x:ZVec D) : RVec D := fun i=>x i

omit [DecidableEq D] in
theorem cast_mulVec (A:ZMat D) (x:ZVec D) :
    castVec (A *ᵥ x)=castMat A *ᵥ castVec x := by
  ext i
  simp [castMat,castVec,Matrix.mulVec,dotProduct]

theorem cast_det_eq (A:ZMat D) : (castMat A).det=(A.det:ℝ) := (Int.cast_det A).symm

theorem cast_det_unit (A:ZMat D) (h:A.det≠0) : IsUnit (castMat A).det := by
  rw [cast_det_eq]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast h)

theorem mulVec_injective (A:ZMat D) (h:A.det≠0) :
    Function.Injective (fun x:RVec D=>castMat A *ᵥ x) := by
  intro x y he
  have hh := congrArg (fun z=> (castMat A)⁻¹ *ᵥ z) he
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ (cast_det_unit A h),one_mulVec,one_mulVec] at hh
  exact hh

/-- A nonsingular integral matrix of index >1 has a nonzero lattice
point in its half-open fundamental parallelepiped. Construct it by
taking a nonintegral inverse-matrix column and subtracting floors. -/
theorem lattice_point_in_box (A:ZMat D) (h:A.det≠0) (hindex:1<A.det.natAbs) :
    ∃ w:ZVec D,∃ α:RVec D,(∀ i,0≤α i ∧ α i<1) ∧
      (∃ j,0<α j) ∧ castMat A *ᵥ α=castVec w ∧ w≠0 := by
  classical
  let B : Matrix D D ℝ := (castMat A)⁻¹
  have hunit := cast_det_unit A h
  have hmul : castMat A*B=1 := mul_nonsing_inv _ hunit
  have hn : ∃ i j : D,0<Int.fract (B i j) := by
    by_contra! hbad
    let C : ZMat D := fun i j=>⌊B i j⌋
    have hc : castMat C=B := by
      ext i j
      have hz : Int.fract (B i j)=0 :=
        le_antisymm (hbad i j) (Int.fract_nonneg _)
      have he := Int.self_sub_floor (B i j)
      rw [hz] at he
      change (⌊B i j⌋:ℝ)=B i j
      linarith
    have hd : (A.det:ℝ)*(C.det:ℝ)=1 := by
      rw [← cast_det_eq A,← cast_det_eq C,hc,← Matrix.det_mul,hmul,Matrix.det_one]
    have hdi : A.det*C.det=1 := by exact_mod_cast hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdi with hh|hh <;>
      rw [hh.1] at hindex <;> norm_num at hindex
  obtain ⟨i,j,hij⟩ := hn
  let γ : RVec D := fun p=>B p j
  let f : ZVec D := fun p=>⌊γ p⌋
  let α : RVec D := fun p=>Int.fract (γ p)
  let e : ZVec D := fun p=>if p=j then 1 else 0
  let w : ZVec D := e-A*ᵥ f
  have hγ : castMat A *ᵥ γ=castVec e := by
    ext p
    have hh := congrArg (fun M:Matrix D D ℝ=>M p j) hmul
    change (∑ q,castMat A p q * B q j)=(1:Matrix D D ℝ) p j at hh
    simp only [Matrix.one_apply] at hh
    simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply,γ,castVec,e]
    split<;>simp_all
  have hα : α=γ-castVec f := by
    ext p
    exact (Int.self_sub_floor (γ p)).symm
  have hrep : castMat A *ᵥ α=castVec w := by
    rw [hα,Matrix.mulVec_sub,hγ,← cast_mulVec]
    ext p
    simp [w,castVec]
  have hαnz : α≠0 := by
    intro hz
    have hh := congrFun hz i
    change Int.fract (B i j)=0 at hh
    linarith
  have hw : w≠0 := by
    intro hz
    rw [hz] at hrep
    have hzero : castMat A *ᵥ (0:RVec D)=castVec (0:ZVec D) := by ext p; simp [castVec]
    exact hαnz (mulVec_injective A h (hrep.trans hzero.symm))
  exact ⟨w,α,fun p=>⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨i,hij⟩,hrep,hw⟩

omit [Fintype D] in
theorem cast_updateCol (A:ZMat D) (j:D) (w:ZVec D) :
    castMat (A.updateCol j w)=(castMat A).updateCol j (castVec w) := by
  ext i k
  by_cases h:k=j <;> simp [castMat,castVec,h]

/-- Exact determinant factor when replacing one ray by a given linear
combination. -/
theorem det_replace (A:ZMat D) (j:D) (w:ZVec D) (α:RVec D)
    (hrep:castMat A *ᵥ α=castVec w) :
    ((A.updateCol j w).det:ℝ)=α j*(A.det:ℝ) := by
  rw [← cast_det_eq,cast_updateCol,← hrep,← cast_det_eq]
  have he : castMat A *ᵥ α=(fun k=>∑ i,α i • castMat A k i) := by
    ext k
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [he,Matrix.det_updateCol_sum]
  rfl

theorem det_replace_smaller (A:ZMat D) (j:D) (w:ZVec D) (α:RVec D)
    (hdet:A.det≠0) (hrep:castMat A *ᵥ α=castVec w)
    (hα:0<α j) (hα1:α j<1) :
    0<(A.updateCol j w).det.natAbs ∧ (A.updateCol j w).det.natAbs<A.det.natAbs := by
  have he := det_replace A j w α hrep
  have hA : (A.det:ℝ)≠0 := by exact_mod_cast hdet
  have hd : abs ((A.updateCol j w).det:ℝ)=α j*abs (A.det:ℝ) := by
    rw [he,abs_mul,abs_of_pos hα]
  have hpos : 0<abs ((A.updateCol j w).det:ℝ) := by rw [hd];exact mul_pos hα (abs_pos.mpr hA)
  have hlt : abs ((A.updateCol j w).det:ℝ)<abs (A.det:ℝ) := by
    rw [hd]
    nlinarith [mul_pos (sub_pos.mpr hα1) (abs_pos.mpr hA)]
  have hpI : (0:ℤ) < |(A.updateCol j w).det| := by exact_mod_cast hpos
  have hlI : |(A.updateCol j w).det| < |A.det| := by exact_mod_cast hlt
  rw [Int.abs_eq_natAbs] at hpI
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at hlI
  exact ⟨by exact_mod_cast hpI,by exact_mod_cast hlI⟩

#print axioms lattice_point_in_box
#print axioms det_replace_smaller
end DouaiStellar


