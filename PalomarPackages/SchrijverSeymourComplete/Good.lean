module
public import DetModel
public import Pencil
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} [Fintype I] [DecidableEq I]

/-- Finitely many linear bad subspaces ensure both nonzero pivots and
    clipping-indecomposability of the contraction. -/
theorem good_family (F : I → V →ₗ[K] (Fin (n+1) → K))
    (hsurj : ∀ i, Function.Surjective (F i))
    (hD : NoClip (detSpan F)) :
    ∃ B : Finset (Submodule K V), (∀ P ∈ B, P ≠ ⊤) ∧
      ∀ w : V, (∀ P ∈ B, w ∉ P) →
        (∀ i, F i w 0 ≠ 0) ∧ NoClip (detContraction F w) := by
  classical
  let Part := {A : Finset I // A.Nonempty ∧ A ≠ Finset.univ}
  have ex : ∀ (A : Part), ∃ v : Fin (n+1) → V, clip A.1 (detVec F v) ∉ detSpan F :=
    fun A => exists_bad_generator F hD A.1 A.2.1 A.2.2
  choose v hv using ex
  let p : I → V →ₗ[K] K := fun i => (LinearMap.proj 0).comp (F i)
  let q : Part → V →ₗ[K] (I → K) :=
    fun A => (clip A.1).comp (firstDet F (Fin.tail (v A)))
  let B₁ : Finset (Submodule K V) := Finset.univ.image (fun i => (p i).ker)
  let B₂ : Finset (Submodule K V) := Finset.univ.image (fun A => (detSpan F).comap (q A))
  refine ⟨B₁ ∪ B₂,?_,?_⟩
  · intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x,hx⟩ := hsurj i (fun _ => 1)
      intro htop
      have H : x ∈ (p i).ker := by rw [htop]; trivial
      have HH := LinearMap.mem_ker.mp H
      simp [p,hx] at HH
    · obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp h
      intro htop
      have H : v A 0 ∈ (detSpan F).comap (q A) := by rw [htop]; trivial
      change q A (v A 0) ∈ detSpan F at H
      exact hv A (by simpa [q,Fin.cons_self_tail] using H)
  · intro w hw
    constructor
    · intro i hi
      exact hw ((p i).ker) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
        (by simpa [p] using hi)
    · intro A ha hb
      let a : Part := ⟨A,ha,hb⟩
      let y := detVec F (Fin.cons w (Fin.tail (v a)))
      refine ⟨y,subset_span ⟨Fin.tail (v a),rfl⟩,?_⟩
      intro hy
      have H : w ∈ (detSpan F).comap (q a) := by
        change q a w ∈ detSpan F
        simpa [q,y,a] using contraction_le F w hy
      exact hw _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩)) H

end DeterminantalKneser
