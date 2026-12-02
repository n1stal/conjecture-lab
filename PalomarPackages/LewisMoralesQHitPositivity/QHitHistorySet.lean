module
public import QHitHistorySource
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
universe u v
variable {K:Type u} [hK:Field K] [hFK:Fintype K]

def hitDelta {V:Type v} [hV:AddCommGroup V] [hM:Module K V] {m:ℕ}
    (U:Fin (m+1)→Submodule K V) (L:ProjectiveLine K V):ℕ :=
  if L.val≤U 0 then 1 else 0

/-- Decorated quotient-line histories. Each line is a geometric choice, and the
decoration is an actual tuple of field elements, not a cardinality surrogate. -/
def HitHistory (m:ℕ) {V:Type v} [hV:AddCommGroup V] [hM:Module K V]
    (U:Fin m→Submodule K V) (i:ℕ) : Type (max u v) :=
  @Nat.rec ( fun k => ∀ {V:Type v} [_hV:AddCommGroup V] [_hM:Module K V],
      (U:Fin k→Submodule K V) → (i:ℕ) → Type (max u v))
    (fun {_V} [_hV:AddCommGroup _V] [_hM:Module K _V] _U i => ULift.{max u v} (Fin (if i=0 then 1 else 0)))
    (fun k rec {V} [_hV:AddCommGroup V] [_hM:Module K V] U i =>
      Σ L:ProjectiveLine K V,
        rec (lineImageRows (tail U) L.val) (i-hitDelta U L) ×
          (Fin (k-(i-hitDelta U L)+containedCount (tail U) L.val)→K) ×
          ULift.{max u v} (Fin (if hitDelta U L ≤ i then 1 else 0)))
    m V hV hM U i

omit hFK in theorem HitHistory_zero {V:Type v} [AddCommGroup V] [Module K V]
    (U:Fin 0→Submodule K V) (i:ℕ) :
    HitHistory 0 U i=ULift.{max u v} (Fin (if i=0 then 1 else 0)) := rfl

omit hFK in theorem HitHistory_succ {V:Type v} [AddCommGroup V] [Module K V] {m:ℕ}
    (U:Fin (m+1)→Submodule K V) (i:ℕ) :
    HitHistory (m+1) U i=
      Σ L:ProjectiveLine K V,
        HitHistory m (lineImageRows (tail U) L.val) (i-hitDelta U L) ×
          (Fin (m-(i-hitDelta U L)+containedCount (tail U) L.val)→K) ×
          ULift.{max u v} (Fin (if hitDelta U L ≤ i then 1 else 0)) := rfl

theorem hitHistory_finite (m:ℕ) : ∀ {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]
    (U:Fin m→Submodule K V) (i:ℕ), Finite (HitHistory m U i) := by
  induction m with
  | zero =>
    intro V _ _ _ U i
    rw [HitHistory_zero]
    infer_instance
  | succ m ih =>
    intro V _ _ _ U i
    rw [HitHistory_succ]
    let : ∀ L:ProjectiveLine K V, Finite (
        HitHistory m (lineImageRows (tail U) L.val) (i-hitDelta U L)) :=
      fun L=>ih (lineImageRows (tail U) L.val) (i-hitDelta U L)
    infer_instance

end
end QHit
