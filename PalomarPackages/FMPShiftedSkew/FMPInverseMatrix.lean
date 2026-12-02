module
public import FMPInverse
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
open Finset Matrix
namespace FMPInverse
noncomputable section
open scoped Classical

def Hmatrix (u m:ℕ→ℕ)(K D:ℕ):Matrix (Fin D) (Fin D) ℚ :=
  fun k j=>Hentry u m K k.val j.val
def Imatrix (u m:ℕ→ℕ)(K D:ℕ):Matrix (Fin D) (Fin D) ℚ :=
  fun k j=>Ientry u m K k.val j.val

theorem Hentry_diag (u m:ℕ→ℕ)(K j:ℕ)(h:m j≤u j)(hK:u j<K):
    Hentry u m K j j=1 := by
  unfold Hentry
  rw [ite_eq_left le_rfl,Nat.sub_self,card_weakSeq _ _ _ _ hK]
  simp [h]

theorem Hmatrix_det (u m:ℕ→ℕ)(K D:ℕ)
    (hdiag:∀j<D,m j≤u j)(hK:∀j<D,u j<K):
    (Hmatrix u m K D).det=1 := by
  have ht:(Hmatrix u m K D).IsLowerTriangular:=by
    intro i j hij
    change Hentry u m K i.val j.val=0
    unfold Hentry
    rw [ite_eq_right (by have : i.val<j.val:=hij;omega)]
  rw [det_of_isLowerTriangular _ ht]
  apply prod_eq_one
  intro i hi
  exact Hentry_diag u m K i.val (hdiag _ i.isLt) (hK _ i.isLt)

theorem Imatrix_mul_Hmatrix (u m:ℕ→ℕ)(K D:ℕ)
    (hU:Antitone u)(hM:Antitone m)(hdiag:∀j<D,m j≤u j):
    Imatrix u m K D*Hmatrix u m K D=1 := by
  ext k j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑h:Fin D,Ientry u m K k.val h.val*Hentry u m K h.val j.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun h=>Ientry u m K k.val h*Hentry u m K h j.val)]
  by_cases hjk:j.val≤k.val
  · have hsub:Icc j.val k.val⊆range D:=by
      intro h hh
      exact mem_range.mpr ((mem_Icc.mp hh).2.trans_lt k.isLt)
    rw [←sum_subset hsub]
    · rw [inverse_convolution _ _ _ _ _ hU hM (hdiag _ j.isLt) hjk]
      by_cases he:j=k
      · simp [he]
      · have hne:j.val≠k.val:=fun h=>he (Fin.ext h)
        simp [Ne.symm he,hne]
    · intro h hr hn
      by_cases hj:j.val≤h
      · have hk:¬h≤k.val:=fun hh=>hn (mem_Icc.mpr ⟨hj,hh⟩)
        simp [Ientry,hk]
      · simp [Hentry,hj]
  · rw [sum_eq_zero]
    · have hne:k≠j:=fun he=>hjk (he ▸ le_rfl)
      simp [hne]
    · intro h hh
      by_cases h1:h≤k.val
      · have h2:¬j.val≤h:=by omega
        simp [Hentry,h2]
      · simp [Ientry,h1]

theorem Hmatrix_mul_Imatrix (u m:ℕ→ℕ)(K D:ℕ)
    (hU:Antitone u)(hM:Antitone m)(hdiag:∀j<D,m j≤u j)(_hK:∀j<D,u j<K):
    Hmatrix u m K D*Imatrix u m K D=1 := by
  have h := Imatrix_mul_Hmatrix u m K D hU hM hdiag
  exact mul_eq_one_comm.mp h

def target (r D:ℕ):Fin D→ℚ :=
  fun j=>if r≤j.val then (-1:ℚ)^(j.val-r) else 0

def Rvector (u m:ℕ→ℕ)(K r D:ℕ):Fin D→ℚ :=
  Matrix.vecMul (target r D) (Imatrix u m K D)

theorem Rvector_relation (u m:ℕ→ℕ)(K r D:ℕ)
    (hU:Antitone u)(hM:Antitone m)(hdiag:∀j<D,m j≤u j):
    Matrix.vecMul (Rvector u m K r D) (Hmatrix u m K D)=target r D := by
  rw [Rvector,Matrix.vecMul_vecMul,Imatrix_mul_Hmatrix _ _ _ _ hU hM hdiag,Matrix.vecMul_one]

theorem Rvector_unique (u m:ℕ→ℕ)(K r D:ℕ)
    (hU:Antitone u)(hM:Antitone m)(hdiag:∀j<D,m j≤u j)(hK:∀j<D,u j<K)
    (R:Fin D→ℚ)(hR:Matrix.vecMul R (Hmatrix u m K D)=target r D):
    R=Rvector u m K r D := by
  unfold Rvector
  rw [← hR,Matrix.vecMul_vecMul,Hmatrix_mul_Imatrix _ _ _ _ hU hM hdiag hK,Matrix.vecMul_one]

#print axioms Rvector_unique
end
end FMPInverse
