module
public import PairTrace

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def tile (H : Matrix (I×J) (I×J) ℂ) (i j:I) : Matrix J J ℂ :=
  Matrix.of (fun a b => H (i,a) (j,b))
theorem tile_adjoint {H : Matrix (I×J) (I×J) ℂ} (hh:H.IsHermitian) (i j:I) :
    (tile H i j)ᴴ=tile H j i := by ext a b; exact hh.apply (j,a) (i,b)
theorem tiles_trace (H : Matrix (I×J) (I×J) ℂ) (i j:I) :
    (tile H i j).trace = SongChen.ptRight H i j := rfl
theorem compress_unit (H : Matrix (I×J) (I×J) ℂ) (i:I) :
    aliceCompress H (Pi.single i 1)=tile H i i := by
  ext a b; rw [aliceCompress_eval]
  simp [tile,Matrix.mulVec_single,dotProduct,Pi.single_apply,apply_ite conj,ite_mul]
theorem dual_compress (H : Matrix (I×J) (I×J) ℂ) (y:J→ℂ) (i j:I) :
    aliceCompress (SongChen.flip H) y i j = ses (tile H i j) y y := by
  rw [aliceCompress_eval]; rfl
theorem ses_dyad (u v x y:J→ℂ) : ses (dyad u v) x y=conj (linf u x)*linf v y := by
  rw [linf_conj]
  simp only [ses,dyad,linf,Matrix.vecMulVec_mulVec,dotProduct_smul]
  simp [MulOpposite.smul_eq_mul_unop,mul_comm]
theorem ses_dyadm (s:ℂ) (u v x y:J→ℂ) :
    ses (s • dyad u v) x y=s*(conj (linf u x)*linf v y) := by
  simp only [ses,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [← ses, ses_dyad]
theorem flipped_all_compress {H : Matrix (I×J) (I×J) ℂ} (hH : H.IsHermitian)
    (hBP : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2) (y:J→ℂ) :
    ∃ z:I→ℂ, ∀ i j, ses (tile H i j) y y=z i*conj (z j) := by
  have he' : (SongChen.flip H*SongChen.flip H).trace.re=(SongChen.flip H).trace.re^2 := by
    rw [SongChen.trace_flip,SongChen.trace_flip_mul,he]
  obtain ⟨z,hz⟩ := every_compression_outer (hH.submatrix Prod.swap) (SongChen.BP_flip H hBP) he' y
  change aliceCompress (SongChen.flip H) y = SongChen.outer z at hz
  exact ⟨z,fun i j => by rw [← dual_compress]; exact congrFun (congrFun hz i) j⟩
theorem tile_moduli {H : Matrix (I×J) (I×J) ℂ} (hH : H.IsHermitian)
    (hBP : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2) :
    ∃ u : I→J→ℂ, (∀ i, tile H i i=dyad (u i) (u i)) ∧
      (∀ i j, modulusPair (tile H i j) (u i) (u j)) := by
  choose u hu using fun i:I => every_compression_outer hH hBP he (Pi.single i 1)
  have hd (i:I) : tile H i i=dyad (u i) (u i) := by rw [← compress_unit,hu]; rfl
  refine ⟨u,hd,?_⟩
  intro i j y
  obtain ⟨z,hz⟩ := flipped_all_compress hH hBP he y
  have root (k:I) : normSq (linf (u k) y)=normSq (z k) := by
    have ht:=hz k k
    rw [hd,ses_dyad,← mul_comm (linf (u k) y),Complex.mul_conj,Complex.mul_conj] at ht
    exact_mod_cast ht
  rw [hz, map_mul,Complex.normSq_conj,root,root]

#print axioms tile_moduli
end
end PPTBoundary

