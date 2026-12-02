module
public import WeightedCount

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem wt_empty (g:ℕ→ℕ→ℚ[X]) : weightFuel 0 (∅ : Finset (ℕ×ℕ)) g=g 0 0 := by
  rfl

theorem wt_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 1 ({(0,0)} : Finset (ℕ×ℕ)) g=g 0 0 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0)} : Finset (ℕ×ℕ))=({(0,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0)} : Finset (ℕ×ℕ)).erase (0,0)=(∅ : Finset (ℕ×ℕ)) by decide,wt_empty]
  have hp0 : ¬0<(({(0,0)} : Finset (ℕ×ℕ)).erase (0,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 2 ({(0,0),(1,0)} : Finset (ℕ×ℕ)) g=g 1 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0)} : Finset (ℕ×ℕ))=({(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0)} : Finset (ℕ×ℕ)) by decide,wt_1]
  have hp0 : 0<(({(0,0),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 2 ({(0,0),(0,1)} : Finset (ℕ×ℕ)) g=g 0 0 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1)} : Finset (ℕ×ℕ))=({(0,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0)} : Finset (ℕ×ℕ)) by decide,wt_1]
  have hp0 : 0<(({(0,0),(0,1)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 3 ({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)) g=g 2 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1]
  have hp0 : 0<(({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 3 ({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)) g=g 1 0 + g 1 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ))=({(0,1),(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1]
  rw [show ({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0),(0,1)} : Finset (ℕ×ℕ)) by decide,wt_2]
  have hp0 : 0<(({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_3 (g:ℕ→ℕ→ℚ[X]) : weightFuel 3 ({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)) g=g 0 0 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ))=({(0,2)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1)} : Finset (ℕ×ℕ)) by decide,wt_2]
  have hp0 : 0<(({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 4 ({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) g=g 3 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1]
  have hp0 : 0<(({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 4 ({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)) g=g 2 0 + 2*g 2 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(0,1),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 4 ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)) g=g 1 1 + g 2 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ))=({(1,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_3_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 4 ({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)) g=2*g 1 0 + g 1 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ))=({(0,2),(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(1,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)) by decide,wt_3]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_4 (g:ℕ→ℕ→ℚ[X]) : weightFuel 4 ({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)) g=g 0 0 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ))=({(0,3)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2)} : Finset (ℕ×ℕ)) by decide,wt_3]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)).erase (0,3)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) g=g 4 4 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=({(4,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)=({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1]
  have hp0 : 0<(({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) g=g 3 0 + 3*g 3 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(0,1),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) g=2*g 2 1 + g 2 2 + g 3 1 + g 3 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ))=({(1,1),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_2_2]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_3_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) g=3*g 2 0 + 3*g 2 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(0,2),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_3_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) g=g 1 0 + g 1 1 + g 2 0 + 2*g 2 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ))=({(0,2),(1,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(1,1)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_2_2]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_4_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) g=3*g 1 0 + g 1 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ))=({(0,3),(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(1,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)) by decide,wt_4]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)).erase (0,3)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_5 (g:ℕ→ℕ→ℚ[X]) : weightFuel 5 ({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)) g=g 0 0 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ))=({(0,4)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)).erase (0,4)=({(0,0),(0,1),(0,2),(0,3)} : Finset (ℕ×ℕ)) by decide,wt_4]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)).erase (0,4)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_1_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) g=g 5 5 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=({(5,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)=({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1_1]
  have hp0 : 0<(({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) g=g 4 0 + 4*g 4 4 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=({(0,1),(4,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(4,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) g=3*g 3 1 + 3*g 3 3 + g 4 1 + 2*g 4 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(1,1),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) g=g 2 2 + 3*g 3 2 + g 4 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ))=({(2,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)).erase (2,1)=({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)).erase (2,1)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_3_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) g=4*g 3 0 + 6*g 3 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(0,2),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_3_3 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) g=g 1 1 + 3*g 2 1 + g 3 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ))=({(1,2)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (1,2)=({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_3_2]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (1,2)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_4_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)) g=6*g 2 0 + 4*g 2 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(0,3),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_4_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,3)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_4_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)) g=2*g 1 0 + g 1 1 + 3*g 2 0 + 3*g 2 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ))=({(0,3),(1,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(1,1)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_3_2]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_4_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,3)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_5_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 6 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)) g=4*g 1 0 + g 1 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ))=({(0,4),(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,4) ∉ ({(1,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (0,4)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_4_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)) by decide,wt_5]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (0,4)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_1_1_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) g=g 6 6 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ))=({(6,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1_1_1]
  have hp0 : 0<(({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) g=g 5 0 + 5*g 5 5 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=({(0,1),(5,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(5,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) g=4*g 4 1 + 6*g 4 4 + g 5 1 + 3*g 5 4 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=({(1,1),(4,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(4,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_2_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) g=3*g 3 2 + g 3 3 + 5*g 4 2 + 3*g 4 3 + g 5 2 + g 5 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ))=({(2,1),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (2,1) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)).erase (2,1)=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,wt_2_2_2]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)).erase (2,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_3_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) g=5*g 4 0 + 10*g 4 4 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=({(0,2),(4,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(4,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_4_3 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) g=g 1 0 + g 1 1 + 3*g 2 0 + 5*g 2 1 + g 3 0 + 3*g 3 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ))=({(0,3),(1,2)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(1,2)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) by decide,wt_3_3]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (1,2)=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_4_2]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (0,3)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (1,2)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_5_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)) g=10*g 2 0 + 5*g 2 2 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(0,4),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,4) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,4)=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,wt_4_1_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_5_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,4)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_5_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)) g=3*g 1 0 + g 1 1 + 6*g 2 0 + 4*g 2 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ))=({(0,4),(1,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,4) ∉ ({(1,1)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,4)=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,wt_4_2]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)) by decide,wt_5_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,4)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_1_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 8 ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) g=g 6 0 + 6*g 6 6 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ))=({(0,1),(6,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(6,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,wt_1_1_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (0,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) g=5*g 5 1 + 10*g 5 5 + g 6 1 + 4*g 6 5 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=({(1,1),(5,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(5,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_2_2_2_2 (g:ℕ→ℕ→ℚ[X]) : weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) g=g 3 3 + 6*g 4 3 + 6*g 5 3 + g 6 3 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ))=({(3,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)).erase (3,1)=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_2_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)).erase (3,1)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_3_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 8 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) g=6*g 5 0 + 15*g 5 5 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=({(0,2),(5,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(5,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,wt_3_1_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (0,2)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

theorem wt_4_4 (g:ℕ→ℕ→ℚ[X]) : weightFuel 8 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) g=g 1 1 + 6*g 2 1 + 6*g 3 1 + g 4 1 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ))=({(1,3)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)).erase (1,3)=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) by decide,wt_4_3]
  have hp0 : 0<(({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)).erase (1,3)).card := by decide
  simp [extendWeight,hp0] <;> ring

theorem wt_2_2_1_1_1_1_1 (g:ℕ→ℕ→ℚ[X]) : weightFuel 9 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) g=6*g 6 1 + 15*g 6 6 + g 7 1 + 5*g 7 6 := by
  rw [weightFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ))=({(1,1),(6,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(6,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,wt_2_1_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,wt_2_2_1_1_1_1]
  have hp0 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (1,1)).card := by decide
  have hp1 : 0<(({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)).erase (6,0)).card := by decide
  simp [extendWeight,hp0,hp1] <;> ring

end BrentiHilbert
