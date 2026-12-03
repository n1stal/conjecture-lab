module
public import StrongContact

@[expose] public section
open Finset Matrix Filter
open scoped Topology Kronecker ComplexConjugate BigOperators ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def frame (A : Matrix I I ℂ) (B : Matrix J J ℂ) (X : Matrix (I×J) (I×J) ℂ) :=
  (A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ

theorem local_ray (x : I → ℂ) (y : J → ℂ) :
    prodRay x y = vecMulVec x (star x) ⊗ₖ vecMulVec y (star y) := by
  ext p q; simp [prodRay,prodKet,vecMulVec,Matrix.kroneckerMap_apply]; ring

theorem frame_kron (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    frame A B (X ⊗ₖ Y) = (A * X * Aᴴ) ⊗ₖ (B * Y * Bᴴ) := by
  simp only [frame,conjTranspose_kronecker,← mul_kronecker_mul]

theorem frame_prodRay (A : Matrix I I ℂ) (B : Matrix J J ℂ) (x : I → ℂ) (y : J → ℂ) :
    frame A B (prodRay x y) = prodRay (A *ᵥ x) (B *ᵥ y) := by
  rw [local_ray,local_ray,frame_kron]
  simp only [mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem frame_preserves_sep (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    {X : Matrix (I×J) (I×J) ℂ} (h : Separable X) : Separable (frame A B X) := by
  obtain ⟨N,w,x,y,hw,rfl⟩ := h
  refine ⟨N,w,(fun i => A *ᵥ x i),(fun i => B *ᵥ y i),hw,?_⟩
  simp_rw [← frame_prodRay,frame,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem pt_kr (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    HildebrandPhysical.pt (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y := by rfl

theorem pt_frame (A : Matrix I I ℂ) (B : Matrix J J ℂ) (X : Matrix (I×J) (I×J) ℂ) :
    HildebrandPhysical.pt (frame A B X) = frame (A.map conj) B (HildebrandPhysical.pt X) := by
  classical
  let exp := fun i k : I => (Matrix.single i k (1 : ℂ)) ⊗ₖ
    (fun j l : J => X (i,j) (k,l) : Matrix J J ℂ)
  have hx : X = ∑ i, ∑ k, exp i k := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply]
    change X _ _ = ∑ s, ∑ t, (single s t (1:ℂ) : Matrix I I ℂ) i k * X (s,j) (t,l)
    simp [Matrix.single_apply,ite_mul,ite_and]
  have hp (F : I → Matrix (I×J) (I×J) ℂ) :
      HildebrandPhysical.pt (∑ i, F i) = ∑ i, HildebrandPhysical.pt (F i) := by
    ext p q; simp [HildebrandPhysical.pt,Matrix.sum_apply]
  have hf (A' : Matrix I I ℂ) (F : I → Matrix (I×J) (I×J) ℂ) :
      frame A' B (∑ i, F i) = ∑ i, frame A' B (F i) := by simp [frame,Matrix.mul_sum,Matrix.sum_mul]
  rw [hx]
  simp only [hf,hp]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  let E : Matrix I I ℂ := single i j (1:ℂ)
  let Y : Matrix J J ℂ := fun a b => X (i,a) (j,b)
  change HildebrandPhysical.pt (frame A B (E ⊗ₖ Y)) = frame (A.map conj) B (HildebrandPhysical.pt (E ⊗ₖ Y))
  rw [frame_kron,pt_kr,pt_kr,frame_kron,Matrix.transpose_mul,Matrix.transpose_mul]
  have e1 : Aᴴᵀ = A.map conj := rfl
  have e2 : (A.map conj)ᴴ = Aᵀ := by ext s t; simp [Matrix.conjTranspose_apply,Matrix.map_apply]
  simp only [e1,e2,Matrix.mul_assoc]

theorem conj_unitary {A : Matrix I I ℂ} (h : A ∈ unitary (Matrix I I ℂ)) :
    A.map conj ∈ unitary (Matrix I I ℂ) := by
  have h1 : Aᴴ*A=1 := h.1
  have h2 : A*Aᴴ=1 := h.2
  have hconj : (A.map conj)ᴴ = Aᴴ.map conj := by ext i j; simp [Matrix.map_apply,Matrix.conjTranspose_apply]
  constructor
  · change (A.map conj)ᴴ * A.map conj = 1
    have e := congrArg (fun M : Matrix I I ℂ => M.map conj) h1
    simpa [hconj,Matrix.map_mul] using e
  · change A.map conj * (A.map conj)ᴴ = 1
    have e := congrArg (fun M : Matrix I I ℂ => M.map conj) h2
    simpa [hconj,Matrix.map_mul] using e

theorem frame_preserves_strict (A : unitary (Matrix I I ℂ)) (B : unitary (Matrix J J ℂ))
    {X : Matrix (I×J) (I×J) ℂ} (h : X.trace=1 ∧ X.PosDef ∧
    (HildebrandPhysical.pt X).PosDef ∧ ¬ Separable X) :
    (frame A B X).trace=1 ∧ (frame A B X).PosDef ∧
      (HildebrandPhysical.pt (frame A B X)).PosDef ∧ ¬Separable (frame A B X) := by
  let K : unitary (Matrix (I×J) (I×J) ℂ) := ⟨_,kronecker_mem_unitary A.property B.property⟩
  let K' : unitary (Matrix (I×J) (I×J) ℂ) := ⟨_,kronecker_mem_unitary (conj_unitary A.property) B.property⟩
  refine ⟨?_,?_,?_,?_⟩
  · change ((K : Matrix _ _ ℂ) * X * star (K : Matrix _ _ ℂ)).trace=1
    rw [trace_mul_cycle,K.property.1,one_mul,h.1]
  · exact (Unitary.isUnit_coe (U:=K)).posDef_star_right_conjugate_iff.mpr h.2.1
  · rw [pt_frame]
    exact (Unitary.isUnit_coe (U:=K')).posDef_star_right_conjugate_iff.mpr h.2.2.1
  · intro hs
    have hf := frame_preserves_sep (A:Matrix I I ℂ)ᴴ (B:Matrix J J ℂ)ᴴ hs
    apply h.2.2.2
    have e : frame (A:Matrix I I ℂ)ᴴ (B:Matrix J J ℂ)ᴴ (frame A B X) = X := by
      simp only [frame,← conjTranspose_kronecker,conjTranspose_conjTranspose]
      change (K : Matrix _ _ ℂ)ᴴ * ((K : Matrix _ _ ℂ) * X * (K : Matrix _ _ ℂ)ᴴ) * (K : Matrix _ _ ℂ)=_
      have ki : (K : Matrix (I×J) (I×J) ℂ)ᴴ * (K : Matrix (I×J) (I×J) ℂ) = 1 := K.property.1
      rw [Matrix.mul_assoc,Matrix.mul_assoc,ki,mul_one,← Matrix.mul_assoc,ki,one_mul]
    exact e ▸ hf

end
end PPTBoundary

namespace PPTBoundary
open Matrix Finset Filter
open scoped Topology ComplexOrder Kronecker BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The entire local-unitary orbit of the product-kernel contact consists of
limits of states whose matrix and partial transpose are both positive definite
but which are nevertheless nonseparable. This proves the inclusion, not its reverse. -/
theorem product_hole_orbit_is_strictPPT_entangled_limit
    (a : Fin 3 ↪ I) (b : Fin 3 ↪ J)
    (A : unitary (Matrix I I ℂ)) (B : unitary (Matrix J J ℂ)) :
    ∃ ρ : ℝ → Matrix (I×J) (I×J) ℂ,
      (∀ t, 0 < t → 2*t ≤ 1 → (ρ t).trace=1 ∧ (ρ t).PosDef ∧
      (HildebrandPhysical.pt (ρ t)).PosDef ∧ ¬Separable (ρ t)) ∧
      Tendsto ρ (𝓝[>] (0:ℝ))
        (𝓝 (frame A B (((Fintype.card (I×J):ℝ)-1)⁻¹ • hole a b))) := by
  let ρ := fun t => frame A B (strongDensity a b t)
  refine ⟨ρ,fun t ht hu => frame_preserves_strict A B (strong_PPT_entangled a b ht hu),?_⟩
  have hc : Continuous ρ := by
    apply continuous_matrix
    intro i j
    unfold ρ frame
    simp only [Matrix.mul_apply]
    apply continuous_finsetSum; intro k _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetSum; intro l _
    exact continuous_const.mul (strongEntry_continuous a b l k)
  have ht := hc.continuousAt (x:=0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
  simpa [ρ,strong_zero,density,total,raw_zero] using ht

#print axioms product_hole_orbit_is_strictPPT_entangled_limit
end
end PPTBoundary
