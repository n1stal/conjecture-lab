module
public import QHitSource
public import QHitLineHistory
@[expose] public section
namespace QHit
open Finset Polynomial Classical
noncomputable section
variable {K:Type*} [Field K] [Fintype K]
variable {m n:ℕ}

theorem boardHit_eq_scaledHit (B:Finset (Fin m×Fin n)) (hm:m≤n) :
    boardHit (K:=K) B=scaledHit (boardSupport (K:=K) B) := by
  unfold boardHit scaledHit commonScale
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    literalHit_eq_common Fintype.one_lt_card hm (matrixCount (K:=K) B),←rowPoly_rank_group]

theorem boardHit_line_history (B:Finset (Fin (m+1)×Fin n)) (hm:m+1≤n) :
    boardHit (K:=K) B = C ((Fintype.card K:ℚ)^m)*
      ∑ L:ProjectiveLine K (Fin n→K),lineHistoryTerm (boardSupport (K:=K) B) L := by
  rw [boardHit_eq_scaledHit B hm]
  apply scaledHit_line_history
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

#print axioms boardHit_line_history
end
end QHit
