module
public import NPDegreeBound
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
@[expose] public section
namespace PureMulti
open Finset MvPolynomial Matrix
noncomputable section

theorem grid_nonvanishing {K:Type*}[Field K][Fintype K] {n:ℕ}
    {p:MvPolynomial (Fin n) K}(hp:p≠0)(hdeg:p.totalDegree<Fintype.card K) :
    ∃ t:Fin n→K,MvPolynomial.eval t p≠0 := by
  classical
  by_contra! hzero
  have hs:=MvPolynomial.schwartz_zippel_totalDegree hp (Finset.univ:Finset K)
  have he : (Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset K))).filter
      (fun t=>MvPolynomial.eval t p=0) = (Finset.univ:Finset (Fin n→K)) := by
    ext t; simp [hzero]
  rw [he] at hs
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at hs
  have hcard : 0 < Fintype.card K := Fintype.card_pos
  have hnz : (Fintype.card K : ℚ≥0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcard)
  rw [Nat.cast_pow,div_self (pow_ne_zero _ hnz)] at hs
  have hh:= (le_div_iff₀ (show (0:ℚ≥0)<Fintype.card K by exact_mod_cast hcard)).mp hs
  rw [one_mul] at hh
  exact (not_le_of_gt hdeg) (by exact_mod_cast hh)

theorem block_specialization_same_field {K R J B I:Type*}[Field K][Fintype K]
    [Fintype R][Fintype J][Fintype B][Fintype I][DecidableEq B]
    {n:ℕ}(A:Fin n→Matrix R B K)(Y:I→Matrix (Fin n) J K)(S:I→Finset (Fin n))
    (hA:∀i,(blockCols A (S i)).rank=(S i).card*Fintype.card B)
    (hY:∀i,((Y i).submatrix (Subtype.val:↥(S i)→Fin n) id).rank=(S i).card)
    (hsize:∑i:I,(S i).card*Fintype.card B < Fintype.card K):
    ∃ t:Fin n→K,∀ i,(S i).card*Fintype.card B≤(blockMatrix A (Y i) t).rank := by
  classical
  let m:I→ℕ:=fun i=>(S i).card*Fintype.card B
  have hex:∀i:I,∃r:Fin (m i)→R,∃c:Fin (m i)→J×B,
      ((polyBlock A (Y i)).submatrix r c).det≠0 := by
    intro i
    let t:Fin n→K:=fun e=>if e∈S i then 1 else 0
    have hv:m i≤((polyBlock A (Y i)).map (MvPolynomial.eval t)).rank := by
      have he:=polyBlock_eval (RingHom.id K) t A (Y i)
      change _ ≤ ((polyBlock A (Y i)).map (eval₂Hom (RingHom.id K) t)).rank
      rw [he]
      simpa [m,t] using block_rank_lower_indicator A (Y i) (S i) (hA i) (hY i)
    obtain ⟨r,c,hc⟩:=QFreeProduct.exists_rank_minor _ (m i) hv
    refine ⟨r,c,?_⟩
    intro he
    have hh:=congrArg (eval₂Hom (RingHom.id K) t) he
    rw [map_zero,QFreeProduct.matrix_minor_eval] at hh
    exact hc hh
  choose r c hrc using hex
  let p:I→MvPolynomial (Fin n) K:=fun i=>((polyBlock A (Y i)).submatrix (r i) (c i)).det
  let P:=∏i:I,p i
  have hp:P≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hrc i)
  have hd:P.totalDegree<Fintype.card K := by
    apply (MvPolynomial.totalDegree_finsetProd Finset.univ p).trans_lt
    apply lt_of_le_of_lt _ hsize
    apply Finset.sum_le_sum
    intro i _
    exact block_minor_degree A (Y i) (r i) (c i)
  obtain ⟨t,ht⟩:=grid_nonvanishing hp hd
  refine ⟨t,?_⟩
  intro i
  have hne:MvPolynomial.eval t (p i)≠0 := by
    intro h
    apply ht
    rw [show P=∏i:I,p i from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  change eval₂Hom (RingHom.id K) t ((polyBlock A (Y i)).submatrix (r i) (c i)).det≠0 at hne
  rw [QFreeProduct.matrix_minor_eval] at hne
  have hr:=Matrix.rank_of_det_ne_zero hne
  have hl:=Matrix.rank_submatrix_le ((polyBlock A (Y i)).map (eval₂Hom (RingHom.id K) t)) (r i) (c i)
  rw [hr,Fintype.card_fin] at hl
  rw [polyBlock_eval] at hl
  simpa [m] using hl

#print axioms grid_nonvanishing
#print axioms block_specialization_same_field
end
end PureMulti
