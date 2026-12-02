module
public import FourierSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K E G I : Type*} [Field K] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
variable {r : ℕ}
set_option linter.unusedSectionVars false

def labelledMap (b : Module.Basis G K (I→K)) (v : E→Fin r→K) (w : E→G) :
    I → (E→K) →ₗ[K] (Fin r→K) := fun i =>
  ∑ e : E, (LinearMap.proj e).smulRight (b (w e) i • v e)

@[simp] theorem labelledMap_apply (b : Module.Basis G K (I→K))
    (v : E→Fin r→K) (w : E→G) (i : I) (x : E→K) :
    labelledMap b v w i x = ∑ e, x e • (b (w e) i • v e) := by
  simp [labelledMap,LinearMap.sum_apply]

@[simp] theorem labelledMap_single (b : Module.Basis G K (I→K))
    (v : E→Fin r→K) (w : E→G) (i : I) (e : E) :
    labelledMap b v w i (Pi.single e 1) = b (w e) i • v e := by
  classical
  rw [labelledMap_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem labelledMap_surj (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    (v : E→Fin r→K) (w : E→G) (hV : span K (range v) = ⊤) (i : I) :
    Function.Surjective (labelledMap b v w i) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←hV]
  apply span_le.mpr
  rintro _ ⟨e,rfl⟩
  have H : b (w e) i • v e ∈ (labelledMap b v w i).range := by
    exact ⟨Pi.single e 1,labelledMap_single b v w i e⟩
  have HH := (labelledMap b v w i).range.smul_mem (b (w e) i)⁻¹ H
  simpa [smul_smul,inv_mul_cancel₀ (basisValue_ne_zero b hb (w e) i)] using HH

/-- The actual nonzero-determinant basis weight set. -/
def matrixBaseSums (v : E→Fin r→K) (w : E→G) : Finset G := by
  classical
  exact Finset.univ.filter (fun s => ∃ e : Fin r→E,
    (Matrix.of (fun j => v (e j))).det ≠ 0 ∧ ∑ j, w (e j) = s)

theorem mem_matrixBaseSums (v : E→Fin r→K) (w : E→G) (s:G) :
    s ∈ matrixBaseSums v w ↔ ∃ e : Fin r→E,
      (Matrix.of (fun j => v (e j))).det ≠ 0 ∧ ∑ j, w (e j) = s := by
  classical
  simp [matrixBaseSums]

theorem basis_sum_mul (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    {T : Type*} [Fintype T] (u : T→G) :
    b (∑ j,u j) = ∏ j,b (u j) := by
  classical
  have H : ∀ A : Finset T, b (∑ j ∈ A,u j) = ∏ j ∈ A,b (u j) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [hb.1]
    | @insert e A he ih => rw [Finset.sum_insert he,Finset.prod_insert he,hb.2,ih]
  exact H Finset.univ

theorem detVec_single (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    (v : E→Fin r→K) (w : E→G) (e : Fin r→E) :
    detVec (labelledMap b v w) (fun j => Pi.single (e j) 1) =
      ((Matrix.of (fun j => v (e j))).det) • b (∑ j,w (e j)) := by
  ext i
  simp only [detVec,labelledMap_single,Pi.smul_apply]
  change (Matrix.detRowAlternating : (Fin r→K) [⋀^Fin r]→ₗ[K] K).toMultilinearMap
    (fun j => b (w (e j)) i • v (e j)) = _
  rw [(Matrix.detRowAlternating : (Fin r→K) [⋀^Fin r]→ₗ[K] K).toMultilinearMap.map_smul_univ]
  change (∏ j, b (w (e j)) i) * (Matrix.of (fun j => v (e j))).det = _
  have he := congrFun (basis_sum_mul b hb (fun j => w (e j))) i
  simp only [Finset.prod_apply] at he
  rw [←he, mul_comm]
  rfl

/-- Common determinant vectors are multilinear in their coefficient tuples. -/
def detMultilinear (F : I → (E→K) →ₗ[K] (Fin r→K)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin r => E→K) (I→K) :=
  MultilinearMap.pi fun i =>
    let d : (E→K) [⋀^Fin r]→ₗ[K] K := AlternatingMap.compLinearMap Matrix.detRowAlternating (F i)
    d.toMultilinearMap

theorem detSpan_labelled (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    (v : E→Fin r→K) (w : E→G) :
    detSpan (labelledMap b v w) = baseSpace b (matrixBaseSums v w) := by
  classical
  let F := labelledMap b v w
  let D := baseSpace b (matrixBaseSums v w)
  have hgen : ∀ e : Fin r→E, detVec F (fun j => Pi.single (e j) 1) ∈ D := by
    intro e
    rw [detVec_single b hb]
    by_cases h : (Matrix.of (fun j => v (e j))).det = 0
    · simp [h]
    · apply D.smul_mem
      exact subset_span ⟨∑ j,w (e j),(mem_matrixBaseSums v w _).mpr ⟨e,h,rfl⟩,rfl⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    let f := detMultilinear F
    change f x ∈ D
    have hx : x = fun j => ∑ e : E, x j e • Pi.single e (1:K) := by
      ext j a
      simp [Pi.single_apply]
    rw [hx,f.map_sum]
    apply D.sum_mem
    intro e _
    rw [f.map_smul_univ]
    apply D.smul_mem
    exact hgen e
  · apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨e,he,rfl⟩ := (mem_matrixBaseSums v w s).mp hs
    have H : detVec F (fun j => Pi.single (e j) 1) ∈ detSpan F :=
      subset_span (mem_range_self _)
    rw [detVec_single b hb] at H
    have HH := (detSpan F).smul_mem ((Matrix.of (fun j => v (e j))).det)⁻¹ H
    simpa [smul_smul,inv_mul_cancel₀ he] using HH

end DeterminantalKneser
