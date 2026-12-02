module
public import QHitMain
public import QHitMatrix
public import QHitSourceWeight
@[expose] public section
namespace QHit
open Polynomial Finset Classical
open scoped BigOperators
noncomputable section
variable {K:Type*} [hK:Field K] [hF:Fintype K]
variable {m n:ℕ}

def boardHit (B:Finset (Fin m×Fin n)) : ℚ[X] :=
  literalHit (Fintype.card K) m n (matrixCount (K:=K) B)

theorem rowPoly_rank_group (B:Finset (Fin m×Fin n)) :
    rowPoly (boardSupport (K:=K) B) =
      ∑ r∈range (m+1), C (matrixCount (K:=K) B r:ℚ)*weight (Fintype.card K) n r := by
  unfold rowPoly
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let U:=boardSupport (K:=K) B
  let f (a:Rows U)(r:ℕ):ℚ[X] := if rowRank a=r then weight (Fintype.card K) n r else 0
  change (∑ a:Rows U,weight (Fintype.card K) n (rowRank a)) = _
  calc
    _ = ∑ a:Rows U,∑ r∈range (m+1),f a r := by
      apply sum_congr rfl
      intro a _
      symm
      rw [sum_eq_single (rowRank a)]
      · simp [f]
      · intro r _ hr
        simp [f,Ne.symm hr]
      · intro h
        exact False.elim (h (mem_range.mpr (by have := rowRank_le_m U a; omega)))
    _ = ∑ r∈range (m+1),∑ a:Rows U,f a r := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      unfold f
      rw [←sum_filter,sum_const]
      change (((univ:Finset (Rows (boardSupport (K:=K) B))).filter (fun a=>rowRank a=r)).card) •
        weight (Fintype.card K) n r = _
      rw [card_rows_rank_eq_count B r,nsmul_eq_mul]
      simp only [map_natCast]

/-- The polynomial from (3.2) of Lewis–Morales, for every rectangular board,
has only nonnegative coefficients. This answers their Conjecture 6.3. -/
theorem lewis_morales_conjecture_6_3 (B:Finset (Fin m×Fin n)) (hm:m≤n) :
    ∀ r:ℕ, 0≤(boardHit (K:=K) B).coeff r := by
  unfold boardHit
  rw [literalHit_eq_common Fintype.one_lt_card hm (matrixCount (K:=K) B),←rowPoly_rank_group]
  apply coeffNonneg_C_mul (literalHit_common_pos Fintype.one_lt_card hm).le
  apply rowPoly_nonnegative m (boardSupport (K:=K) B)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact hm

#print axioms lewis_morales_conjecture_6_3
end
end QHit
