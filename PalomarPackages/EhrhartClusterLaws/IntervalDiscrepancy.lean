module
public import BraunAlignment
public import Mathlib.Data.Int.Interval
@[expose] public section
open Set Finset MeasureTheory
namespace BraunQuestion
theorem interval_discrepancy {a b : ℝ} (hab:a≤b) :
    |(Nat.card {z:ℤ // (z:ℝ)∈Set.Icc a b}:ℝ)-volume.real (Set.Icc a b)|≤1 := by
  classical
  let e:{z:ℤ // (z:ℝ)∈Set.Icc a b} ≃ ↥(Finset.Icc ⌈a⌉ ⌊b⌋) :=
    { toFun:=fun z=>⟨z.val,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr z.property.1,Int.le_floor.mpr z.property.2⟩⟩
      invFun:=fun z=>⟨z.val,⟨Int.ceil_le.mp (Finset.mem_Icc.mp z.property).1,Int.le_floor.mp (Finset.mem_Icc.mp z.property).2⟩⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Real.volume_real_Icc_of_le hab]
  have hi:⌈a⌉≤⌊b⌋+1 := (Int.ceil_le_floor_add_one a).trans (by linarith [Int.floor_mono hab])
  have E:(↑((Finset.Icc ⌈a⌉ ⌊b⌋).card):ℝ)=(⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hi
  rw [E,abs_le]
  constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b,Int.le_ceil a,Int.ceil_lt_add_one a]
#print axioms interval_discrepancy
end BraunQuestion
