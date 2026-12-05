module
public import RootSumKernelContraction
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex
open scoped BigOperators Classical ComplexOrder
set_option maxHeartbeats 500000

lemma disk_first_two_sum {n:ℕ}{f:Fin (n+2)→ℂ}
    (hf:∀j,1<j→f j=0):∑j,f j=f 0+f 1:=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have hz:(∑i:Fin n,f i.succ.succ)=0:=by
    apply Finset.sum_eq_zero
    intro i _
    apply hf
    change 1 < i.val+1+1
    omega
  rw [hz,add_zero]
  rfl

lemma disk_gram_entry {n:ℕ}(L:Matrix (Fin n) (Fin n) ℂ) (h:Fin n→ℂ) (i j:Fin n):
    (L*Matrix.diagonal h*Lᴴ) i j=∑k,L i k*h k*star (L j k):=by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]

lemma disk_lower_gram_00 {n:ℕ}(L:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (ht:L.IsLowerTriangular) (h:Fin (n+2)→ℂ):
    (L*Matrix.diagonal h*Lᴴ) 0 0=L 0 0*h 0*star (L 0 0):=by
  rw [disk_gram_entry,Finset.sum_eq_single 0]
  · intro j _ hj
    have hlt:(0:Fin (n+2))<j:=Fin.pos_iff_ne_zero.mpr hj
    have he:L 0 j=0:=ht (show OrderDual.toDual j<OrderDual.toDual (0:Fin (n+2)) from hlt)
    simp [he]
  · simp

lemma disk_lower_gram_10 {n:ℕ}(L:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (ht:L.IsLowerTriangular) (h:Fin (n+2)→ℂ):
    (L*Matrix.diagonal h*Lᴴ) 1 0=L 1 0*h 0*star (L 0 0):=by
  rw [disk_gram_entry,Finset.sum_eq_single 0]
  · intro j _ hj
    have hlt:(0:Fin (n+2))<j:=Fin.pos_iff_ne_zero.mpr hj
    have he:L 0 j=0:=ht (show OrderDual.toDual j<OrderDual.toDual (0:Fin (n+2)) from hlt)
    simp [he]
  · simp

lemma disk_lower_gram_11 {n:ℕ}(L:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (ht:L.IsLowerTriangular) (h:Fin (n+2)→ℂ):
    (L*Matrix.diagonal h*Lᴴ) 1 1=
      L 1 0*h 0*star (L 1 0)+L 1 1*h 1*star (L 1 1):=by
  rw [disk_gram_entry]
  apply disk_first_two_sum
  intro j hj
  have he:L 1 j=0:=ht (show OrderDual.toDual j<OrderDual.toDual (1:Fin (n+2)) from hj)
  simp [he]

lemma disk_lower_mul_10 {n:ℕ}(C L:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (ht:C.IsLowerTriangular):
    (C*L) 1 0=C 1 0*L 0 0+C 1 1*L 1 0:=by
  rw [Matrix.mul_apply]
  apply disk_first_two_sum
  intro j hj
  rw [ht (show OrderDual.toDual j<OrderDual.toDual (1:Fin (n+2)) from hj),zero_mul]

lemma disk_ldl_offdiag_second {n:ℕ}
    (C L:Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (ht:C.IsLowerTriangular)
    (hCL:C*L=1) (d:Fin (n+2)→ℂ):
    (C*Matrix.diagonal d*L) 1 0=C 1 1*(d 1-d 0)*L 1 0:=by
  have hdt:(Matrix.diagonal d).IsLowerTriangular:=Matrix.blockTriangular_diagonal _
  rw [disk_lower_mul_10 _ _ (ht.mul hdt),Matrix.mul_diagonal,Matrix.mul_diagonal]
  have hh:C 1 0*L 0 0+C 1 1*L 1 0=0:=by
    rw [←disk_lower_mul_10 _ _ ht,hCL,Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one)]
  have he:C 1 0*L 0 0=-(C 1 1*L 1 0):=eq_neg_of_add_eq_zero_left hh
  calc
    _=(C 1 0*L 0 0)*d 0+C 1 1*d 1*L 1 0:=by ring
    _=_:=by rw [he];ring

/-- Quantitative second-pivot loss. No normalization of the triangular
factor's diagonal is assumed; its diagonal scaling cancels exactly. -/
theorem disk_ldl_second_loss {n:ℕ}(K:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hK:K.PosDef) (d:Fin (n+2)→ℂ):
    let C:=LDL.lowerInv hK
    let L:=LDL.lower hK
    let h:=LDL.diagEntries hK
    let E:=C*Matrix.diagonal d*L
    ‖E 1 0‖^2*‖h 0‖/‖h 1‖=
      ‖d 1-d 0‖^2*‖K 1 0‖^2/(‖K 0 0‖*‖K 1 1‖-‖K 1 0‖^2):=by
  dsimp only
  let C:=LDL.lowerInv hK
  let L:=LDL.lower hK
  let h:=LDL.diagEntries hK
  let E:=C*Matrix.diagonal d*L
  change ‖E 1 0‖^2*‖h 0‖/‖h 1‖=_
  letI : Invertible C:=LDL.invertibleLowerInv hK
  have hCL:C*L=1:=by change C*C⁻¹=1;exact Matrix.mul_inv_of_invertible (A:=C)
  have hCt:C.IsLowerTriangular:=LDL.isLowerTriangular_lowerInv hK
  have hLt:L.IsLowerTriangular:=LDL.isLowerTriangular_lower hK
  have hLK:L*Matrix.diagonal h*Lᴴ=K:=LDL.lower_conj_diag hK
  have hDiag (i:Fin (n+2)):C i i*L i i=1:=by
    rw [←disk_lower_mul_diagonal hCt hLt,hCL,Matrix.one_apply_eq]
  have hDiagNorm (i:Fin (n+2)):‖C i i‖*‖L i i‖=1:=by
    rw [←norm_mul,hDiag,norm_one]
  have hLnonzero (i:Fin (n+2)):‖L i i‖≠0:=by
    intro he
    have hh:=hDiagNorm i
    rw [he,mul_zero] at hh
    norm_num at hh
  have hhpos (i:Fin (n+2)):0<‖h i‖:=
    norm_pos_iff.mpr ((disk_ldl_diagonal_pos hK i).ne')
  have hE:E 1 0=C 1 1*(d 1-d 0)*L 1 0:=disk_ldl_offdiag_second _ _ hCt hCL d
  have h00:‖K 0 0‖=‖L 0 0‖^2*‖h 0‖:=by
    rw [←hLK,disk_lower_gram_00 _ hLt _,norm_mul,norm_mul,norm_star]
    ring
  have h10:‖K 1 0‖^2=‖L 1 0‖^2*‖h 0‖^2*‖L 0 0‖^2:=by
    rw [←hLK,disk_lower_gram_10 _ hLt _,norm_mul,norm_mul,norm_star]
    ring
  have h11:‖K 1 1‖=‖L 1 0‖^2*‖h 0‖+‖L 1 1‖^2*‖h 1‖:=by
    rw [←hLK,disk_gram_diagonal_norm L h (fun i=>(disk_ldl_diagonal_pos hK i).le)]
    -- All terms beyond the first two vanish, using the same two-term
    -- splitting identity in the real scalar sum.
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have hz:(∑i:Fin n,‖L 1 i.succ.succ‖^2*‖h i.succ.succ‖)=0:=by
      apply Finset.sum_eq_zero
      intro i _
      have hlt:(1:Fin (n+2)) < i.succ.succ:=by
        change 1 < i.val+1+1
        omega
      rw [hLt (show OrderDual.toDual i.succ.succ<OrderDual.toDual (1:Fin (n+2)) from hlt)]
      simp
    rw [hz,add_zero]
    rfl
  have hCinv:‖C 1 1‖=‖L 1 1‖⁻¹:=by
    rw [←one_div]
    exact (eq_div_iff (hLnonzero 1)).mpr (hDiagNorm 1)
  rw [hE,norm_mul,norm_mul,hCinv,h00,h10,h11]
  have hden:‖L 0 0‖^2*‖h 0‖*
      (‖L 1 0‖^2*‖h 0‖+‖L 1 1‖^2*‖h 1‖)-
      ‖L 1 0‖^2*‖h 0‖^2*‖L 0 0‖^2=
      ‖L 0 0‖^2*‖h 0‖*‖L 1 1‖^2*‖h 1‖:=by ring
  rw [hden]
  field_simp [hLnonzero 0,hLnonzero 1,(hhpos 0).ne',(hhpos 1).ne'] <;> ring

#print axioms disk_ldl_second_loss
end Erdos1976RootSum
