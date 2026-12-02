module
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

/-- Coordinate clipping onto a specified set of coordinates. -/
def clip (A : Finset I) [DecidableEq I] : (I → K) →ₗ[K] (I → K) where
  toFun x i := if i ∈ A then x i else 0
  map_add' x y := by ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ A <;> simp [h]

@[simp] theorem clip_apply [DecidableEq I] (A : Finset I) (x : I → K) (i : I) :
    clip A x i = if i ∈ A then x i else 0 := rfl

/-- No nontrivial coordinate partition decomposes this subspace. -/
def NoClip [Fintype I] [DecidableEq I] (D : Submodule K (I → K)) : Prop :=
  ∀ A : Finset I, A.Nonempty → A ≠ Finset.univ →
    ∃ x ∈ D, clip A x ∉ D

/-- The common determinant vector of an ordered tuple. -/
def detVec (F : I → V →ₗ[K] (Fin n → K)) (v : Fin n → V) : I → K :=
  fun i => (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K) (fun j => F i (v j))

def detSpan (F : I → V →ₗ[K] (Fin n → K)) : Submodule K (I → K) :=
  span K (range (detVec F))

def detContraction (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V) :
    Submodule K (I → K) :=
  span K (range (fun v : Fin n → V => detVec F (Fin.cons w v)))

theorem contraction_le (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V) :
    detContraction F w ≤ detSpan F := by
  apply span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact subset_span (show detVec F (Fin.cons w v) ∈ range (detVec F) from ⟨Fin.cons w v,rfl⟩)

/-- The determinant with all but its first vector fixed is a linear map. -/
def firstDet (F : I → V →ₗ[K] (Fin (n+1) → K)) (v : Fin n → V) :
    V →ₗ[K] (I → K) :=
  LinearMap.pi fun i =>
    let d : V [⋀^Fin (n+1)]→ₗ[K] K := AlternatingMap.compLinearMap Matrix.detRowAlternating (F i)
    d.toMultilinearMap.toLinearMap (Fin.cons 0 v) 0

@[simp] theorem firstDet_apply (F : I → V →ₗ[K] (Fin (n+1) → K))
    (v : Fin n → V) (w : V) : firstDet F v w = detVec F (Fin.cons w v) := by
  ext i
  have h : Function.update (Fin.cons (0:V) v : Fin (n+1) → V) 0 w = (Fin.cons w v : Fin (n+1) → V) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  simp [firstDet,MultilinearMap.toLinearMap_apply,h,detVec]

/-- A witness to failure of clipping can be chosen among determinant generators. -/
theorem exists_bad_generator [Fintype I] [DecidableEq I]
    (F : I → V →ₗ[K] (Fin n → K)) (h : NoClip (detSpan F))
    (A : Finset I) (ha : A.Nonempty) (hb : A ≠ Finset.univ) :
    ∃ v : Fin n → V, clip A (detVec F v) ∉ detSpan F := by
  obtain ⟨x,hx,hout⟩ := h A ha hb
  by_contra! H
  apply hout
  have he : detSpan F ≤ (detSpan F).comap (clip A) := span_le.mpr (by
    rintro _ ⟨v,rfl⟩; exact H v)
  exact he hx

end DeterminantalKneser
