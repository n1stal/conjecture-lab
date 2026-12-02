module
public import Swap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]




theorem norm2_tensor (x y : α → ℂ) : norm2 (tensorVec x y)=norm2 x*norm2 y := by
  simp [norm2,tensorVec,Fintype.sum_prod_type,Complex.normSq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]

theorem quad_add (A B : Matrix α α ℂ) (v : α → ℂ) : quad (A+B) v=quad A v+quad B v := by
  simp [quad_eq_ip,Matrix.add_mulVec,ip_add_right]

theorem projection_overlap (P : Matrix (α × α) (α × α) ℂ) (hh : P.IsHermitian)
    (hid : P*P=P) (hs : SchmidtBound P) (x y : α → ℂ) :
    2*(quad P (tensorVec x y)).re ≤ norm2 x*norm2 y := by
  let z := tensorVec x y
  let v := P *ᵥ z
  have hv : P *ᵥ v=v := by rw [show v=P *ᵥ z from rfl,Matrix.mulVec_mulVec,hid]
  have hq : ip z v=ip v v := by
    calc
      _ = ip z (P *ᵥ v) := by rw [hv]
      _ = _ := by rw [ip_mulVec_adj,hh.eq]
  have hq' : ip v z=ip v v := by
    calc
      _ = ip (Pᴴ *ᵥ z) z := by rw [hh.eq]
      _ = ip z (P *ᵥ z) := (ip_mulVec_adj _ _ _).symm
      _ = _ := hq
  have hb := hs v hv x y
  change 2*Complex.normSq (ip v z) ≤ _ at hb
  rw [hq',ip_self] at hb
  simp only [Complex.normSq_ofReal] at hb
  change 2*(quad P z).re ≤ _
  rw [quad_eq_ip,show P *ᵥ z=v from rfl,hq,ip_self,Complex.ofReal_re]
  by_cases hzero : norm2 v=0
  · rw [hzero,mul_zero]; exact mul_nonneg (norm2_nonneg x) (norm2_nonneg y)
  · have hp : 0<norm2 v := lt_of_le_of_ne (norm2_nonneg v) (Ne.symm hzero)
    apply le_of_mul_le_mul_left ?_ hp
    nlinarith

theorem reflection_of_projection (P : Matrix (α × α) (α × α) ℂ)
    (hh : P.IsHermitian) (hid : P*P=P)
    (ht : trace P=(Fintype.card α : ℂ)*((Fintype.card α : ℂ)-1)/2)
    (hs : SchmidtBound P) : reflectionHyp (1-(P+P)) := by
  have hp : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hh.eq,hid] at h
  refine ⟨Matrix.isHermitian_one.sub (hh.add hh),?_,?_,?_,?_⟩
  · simp only [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,hid]
    abel
  · rw [trace_sub,trace_add,ht,Matrix.trace_one,Fintype.card_prod,Nat.cast_mul]
    ring
  · intro x y
    change 0 ≤ (quad (1-(P+P)) (tensorVec x y)).re
    rw [quad_sub,quad_one,quad_add,norm2_tensor]
    have he := projection_overlap P hh hid hs x y
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    linarith
  · have he : (1:Matrix (α×α) (α×α) ℂ)-(1-(P+P))=P+P := by abel
    rw [he]
    exact hp.add hp

/-- Song–Chen Conjecture 13, in the equivalent orthogonal-projector formulation.
The trace hypothesis is dimension m(m−1)/2. The Schmidt amplitude condition is
stated via its homogeneous product-overlap characterization, for all vectors in
that range. The conclusion explicitly supplies the local unitary and exact projector. -/
theorem conjecture13 (m : ℕ) (P : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
    (hh : P.IsHermitian) (hid : P*P=P)
    (ht : trace P=(m : ℂ)*((m : ℂ)-1)/2)
    (hs : SchmidtBound P) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ P=localAntisymProjection U := by
  have hr := reflection_of_projection P hh hid (by simpa using ht) hs
  obtain ⟨U,hu,hentry⟩ := reflection_swap _ hr
  refine ⟨U,hu,mul_eq_one_comm.mp hu,?_⟩
  ext p q
  rcases p with ⟨i,a⟩; rcases q with ⟨j,b⟩
  have he := hentry i j a b
  change (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (i,a) (j,b) -
    (P (i,a) (j,b)+P (i,a) (j,b))=U a j*conj (U b i) at he
  rw [Matrix.one_apply] at he
  change P (i,a) (j,b)=((if (i,a)=(j,b) then 1 else 0)-U a j*conj (U b i))/2
  linear_combination -he/2

#print axioms conjecture13

end
end SongChen
