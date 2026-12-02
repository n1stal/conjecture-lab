module
public import QHitHistorySet
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
universe u v
variable {K:Type u} [Field K] [Fintype K]
variable {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] [Fintype V] in theorem hitHistory_card_zero (U:Fin 0→Submodule K V) (i:ℕ) :
    Nat.card (HitHistory 0 U i) = if i=0 then 1 else 0 := by
  rw [HitHistory_zero,Nat.card_ulift,Nat.card_fin]

theorem hitHistory_card_step {m:ℕ} (U:Fin (m+1)→Submodule K V) (i:ℕ) :
    Nat.card (HitHistory (m+1) U i) =
      ∑ L:ProjectiveLine K V,
        Nat.card (HitHistory m (lineImageRows (tail U) L.val) (i-hitDelta U L)) *
          (Fintype.card K)^(m-(i-hitDelta U L)+containedCount (tail U) L.val) *
          (if hitDelta U L ≤ i then 1 else 0) := by
  rw [HitHistory_succ]
  let : ∀ L:ProjectiveLine K V,Finite (HitHistory m (lineImageRows (tail U) L.val)
      (i-hitDelta U L)) := fun L=>hitHistory_finite m (lineImageRows (tail U) L.val) (i-hitDelta U L)
  let : ∀ L:ProjectiveLine K V,Finite (
      HitHistory m (lineImageRows (tail U) L.val) (i-hitDelta U L) ×
          (Fin (m-(i-hitDelta U L)+containedCount (tail U) L.val)→K) ×
          ULift.{max u v} (Fin (if hitDelta U L ≤ i then 1 else 0))) := fun L=>inferInstance
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro L _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_ulift,Nat.card_fin,Nat.card_fin,
     Nat.card_eq_fintype_card (α:=K)]
  exact (mul_assoc _ _ _).symm

theorem hitHistory_card_above (m:ℕ):∀ {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]
    (U:Fin m→Submodule K V) (i:ℕ), m < i → Nat.card (HitHistory m U i)=0 := by
  induction m with
  | zero =>
      intro V _ _ _ U i hi
      rw [hitHistory_card_zero]
      exact ite_eq_right (by omega)
  | succ m ih =>
      intro V _ _ _ U i hi
      rw [hitHistory_card_step]
      apply Finset.sum_eq_zero
      intro L _
      have hδ:hitDelta U L≤1:=by unfold hitDelta;split_ifs <;> omega
      have hh:=ih (lineImageRows (tail U) L.val) (i-hitDelta U L) (by omega)
      rw [hh,zero_mul,zero_mul]

end
end QHit
