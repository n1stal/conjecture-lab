module
public import Negativity
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem projector_trace_rank (P : Matrix α α ℂ) (hP : P.IsHermitian) (hid : P*P=P) : trace P=(P.rank:ℂ) := by
  let U : Matrix α α ℂ := hP.eigenvectorUnitary
  let d : α→ℂ := fun i => hP.eigenvalues i
  let V := Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) hP.eigenvectorUnitary
  have he : P=V (diagonal d) := hP.spectral_theorem
  have hi : diagonal d * diagonal d=diagonal d := by
    have hh := hid
    rw [he,← map_mul] at hh
    exact V.injective hh
  have h01 (i : α) : d i=0 ∨ d i=1 := by
    have h := congrFun (congrFun hi i) i
    rw [diagonal_mul_diagonal,diagonal_apply_eq,diagonal_apply_eq] at h
    change d i*d i=d i at h
    have hzero : d i*(d i-1)=0 := by rw [mul_sub,mul_one,h,sub_self]
    exact (mul_eq_zero.mp hzero).imp_right sub_eq_zero.mp
  have hU : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Unitary.isUnit_coe (U := hP.eigenvectorUnitary)
  have hUH : IsUnit Uᴴ.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact (Unitary.isUnit_coe (U := hP.eigenvectorUnitary)).star
  have hP' : P=U*diagonal d*Uᴴ := he
  have hr : P.rank=Fintype.card {i // d i ≠ 0} := by
    rw [hP',rank_mul_eq_left_of_isUnit_det _ _ hUH,rank_mul_eq_right_of_isUnit_det _ _ hU,rank_diagonal]
  have hd : (∑ i, d i)=(Fintype.card {i // d i ≠0}:ℂ) := by
    have hf (i : α) : d i=if d i≠0 then 1 else 0 := by
      rcases h01 i with hi|hi <;> simp [hi]
    calc
      _ = ∑ i, if d i≠0 then (1:ℂ) else 0 := sum_congr rfl (fun i _ => hf i)
      _ = (Fintype.card {i // d i≠0}:ℂ) := by
        rw [Fintype.card_subtype,← Finset.sum_filter]
        simp
  rw [hP.trace_eq_sum_eigenvalues,hr]
  exact hd


theorem normSq_inv_sqrt_norm2 {γ : Type*} [Fintype γ] [DecidableEq γ] (u : γ→ℂ) :
    Complex.normSq (↑((Real.sqrt (norm2 u))⁻¹) : ℂ)= (norm2 u)⁻¹ := by
  rw [Complex.normSq_ofReal,← mul_inv,Real.mul_self_sqrt (norm2_nonneg u)]

theorem homogeneous_schmidt_of_unit (P : Matrix (α×α) (α×α) ℂ) (hs : UnitSchmidtBound P) : SchmidtBound P := by
  intro v hv x y
  by_cases h0v : norm2 v=0
  · have he := (norm2_zero_iff v).mp h0v
    simp [he,ip,norm2]
  by_cases h0x : norm2 x=0
  · have he := (norm2_zero_iff x).mp h0x
    simp [he,tensorVec,ip,dotProduct,norm2]
  by_cases h0y : norm2 y=0
  · have he := (norm2_zero_iff y).mp h0y
    simp [he,tensorVec,ip,dotProduct,norm2]
  let cv : ℂ := ↑((Real.sqrt (norm2 v))⁻¹)
  let cx : ℂ := ↑((Real.sqrt (norm2 x))⁻¹)
  let cy : ℂ := ↑((Real.sqrt (norm2 y))⁻¹)
  have hcv : Complex.normSq cv=(norm2 v)⁻¹ := by simpa only [cv] using normSq_inv_sqrt_norm2 v
  have hcx : Complex.normSq cx=(norm2 x)⁻¹ := by simpa only [cx] using normSq_inv_sqrt_norm2 x
  have hcy : Complex.normSq cy=(norm2 y)⁻¹ := by simpa only [cy] using normSq_inv_sqrt_norm2 y
  have hnv : norm2 (cv • v)=1 := by rw [norm2_smul,hcv,inv_mul_cancel₀ h0v]
  have hnx : norm2 (cx • x)=1 := by rw [norm2_smul,hcx,inv_mul_cancel₀ h0x]
  have hny : norm2 (cy • y)=1 := by rw [norm2_smul,hcy,inv_mul_cancel₀ h0y]
  have hpv : P *ᵥ (cv • v)=cv • v := by rw [Matrix.mulVec_smul,hv]
  have hb := hs (cv•v) hpv hnv (cx•x) (cy•y) hnx hny
  have ht : tensorVec (cx•x) (cy•y)=(cx*cy)•tensorVec x y := by
    funext p; simp [tensorVec,Pi.smul_apply,smul_eq_mul]; ring
  rw [ht,ip_smul_left,ip_smul_right,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,hcv,hcx,hcy] at hb
  have hposv : 0<norm2 v := lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0v)
  have hposx : 0<norm2 x := lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0x)
  have hposy : 0<norm2 y := lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0y)
  have hpos : 0<norm2 v*norm2 x*norm2 y := by positivity
  apply (le_of_mul_le_mul_left ?_ (show 0<(norm2 v*norm2 x*norm2 y)⁻¹ by positivity))
  have he : (norm2 v*norm2 x*norm2 y)⁻¹*(norm2 v*norm2 x*norm2 y)=1 := inv_mul_cancel₀ (ne_of_gt hpos)
  rw [he]
  rw [mul_inv, mul_inv] -- rewrite inverse of product as product of inverses
  nlinarith

theorem conjecture13_rank (m : ℕ) (P : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
    (hh : P.IsHermitian) (hid : P*P=P) (hr : 2*P.rank=m*(m-1))
    (hs : UnitSchmidtBound P) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ P=localAntisymProjection U := by
  apply conjecture13 m P hh hid _ (homogeneous_schmidt_of_unit P hs)
  rw [projector_trace_rank P hh hid]
  cases m with
  | zero => simp at hr ⊢; exact_mod_cast hr
  | succ m =>
    have he : (2:ℂ)*(P.rank:ℂ)=((m+1:ℕ):ℂ)*(m:ℂ) := by exact_mod_cast hr
    push_cast at he ⊢
    linear_combination he/2

#print axioms conjecture13_rank
end
end SongChen
