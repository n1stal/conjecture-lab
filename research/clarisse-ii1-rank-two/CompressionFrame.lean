module
public import ContactNormal
public import RankOne

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators Kronecker
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def aliceCompress (H : Matrix (I×J) (I×J) ℂ) (x : I→ℂ) : Matrix J J ℂ := SongChen.compress H x
def firstFrame (U : Matrix I I ℂ) (H : Matrix (I×J) (I×J) ℂ) :=
  (U ⊗ₖ (1:Matrix J J ℂ))ᴴ * H * (U ⊗ₖ (1:Matrix J J ℂ))
theorem aliceCompress_eval (H : Matrix (I×J) (I×J) ℂ) (x : I→ℂ) (a b : J) :
    aliceCompress H x a b = star x ⬝ᵥ ((Matrix.of fun i j => H (i,a) (j,b)) *ᵥ x) :=
  SongChen.quad_eq_dot _ _

theorem block_firstFrame (U : Matrix I I ℂ) (H : Matrix (I×J) (I×J) ℂ)
    (a b : J) : (Matrix.of fun i j => firstFrame U H (i,a) (j,b)) =
      Uᴴ * (Matrix.of fun i j => H (i,a) (j,b)) * U := by
  ext i j
  simp [firstFrame,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_kronecker,
    Matrix.one_apply,ite_mul,mul_ite,Matrix.kroneckerMap_apply]

theorem aliceCompress_firstFrame (U : Matrix I I ℂ) (H : Matrix (I×J) (I×J) ℂ) (x : I→ℂ) :
    aliceCompress (firstFrame U H) x = aliceCompress H (U *ᵥ x) := by
  ext a b
  rw [aliceCompress_eval,aliceCompress_eval,block_firstFrame]
  simp [Matrix.star_mulVec,Matrix.mulVec_mulVec,← dotProduct_mulVec,Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

theorem unitary_frame_data {H : Matrix (I×J) (I×J) ℂ} (hH : H.IsHermitian)
    (hBP : SongChen.BP H) (U : unitary (Matrix I I ℂ)) :
    (firstFrame U H).IsHermitian ∧ SongChen.BP (firstFrame U H) ∧
    (firstFrame U H).trace=H.trace ∧
    (firstFrame U H * firstFrame U H).trace=(H*H).trace := by
  let V : Matrix (I×J) (I×J) ℂ := (U : Matrix I I ℂ) ⊗ₖ (1:Matrix J J ℂ)
  have hV : V ∈ unitary (Matrix (I×J) (I×J) ℂ) := kronecker_mem_unitary U.property (one_mem _)
  have hv : V * Vᴴ=1 := hV.2
  refine ⟨?_,?_,?_,?_⟩
  · unfold firstFrame Matrix.IsHermitian; simp [hH.eq,Matrix.mul_assoc]
  · intro x y
    rw [← SongChen.compress_quad]
    change 0 ≤ (SongChen.quad (aliceCompress (firstFrame U H) x) y).re
    rw [aliceCompress_firstFrame]; exact (by
      simpa [aliceCompress,SongChen.compress_quad] using hBP (U.val *ᵥ x) y)
  · change (Vᴴ*H*V).trace=H.trace
    rw [trace_mul_cycle,hv,one_mul]
  · change ((Vᴴ*H*V)*(Vᴴ*H*V)).trace=(H*H).trace
    have he : (Vᴴ*H*V)*(Vᴴ*H*V)=Vᴴ*(H*H)*V := by
      calc
        _ = Vᴴ * H * (V*Vᴴ) * H * V := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hv,mul_one,Matrix.mul_assoc]
    rw [he,trace_mul_cycle,hv,one_mul]

#check Matrix.IsHermitian.spectral_theorem
#check Unitary.coe_star_mul_self
#check Matrix.vecMulVec_mul
#check Matrix.vecMulVec_mulVec
#check Matrix.col_diagonal
end
end PPTBoundary

