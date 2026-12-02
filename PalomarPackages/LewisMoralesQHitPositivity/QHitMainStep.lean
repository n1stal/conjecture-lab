module
public import QHitAverage
public import QHitFiber
@[expose] public section
namespace QHit
open Polynomial Finset Classical
open scoped BigOperators
noncomputable section
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def rowPoly {m:ℕ} (U:Fin m→Submodule K V) : ℚ[X] :=
  ∑ a:Rows U,weight (Fintype.card K) (Module.finrank K V) (rowRank a)

def quotientPoly {m:ℕ} (U:Fin m→Submodule K V) (v:V) : ℚ[X] :=
  ∑ a:Rows U,
    (weight (Fintype.card K) (Module.finrank K V-1) (rowRank (quotRows U v a))).comp
      (C ((Fintype.card K:ℚ)⁻¹)*X)

theorem rowPoly_empty (U:Fin 0→Submodule K V) : rowPoly U=1 := by
  unfold rowPoly
  simp_rw [rowRank_empty,weight_zero]
  rw [Fintype.sum_unique]

theorem quotient_term_weight {m:ℕ} (U:Fin m→Submodule K V) (a:Rows U)
    (hm:m<Module.finrank K V) (v:V) (hv:v≠0) :
    weight (Fintype.card K) (Module.finrank K V) 1 *
      (weight (Fintype.card K) (Module.finrank K V-1) (rowRank (quotRows U v a))).comp
        (C ((Fintype.card K:ℚ)⁻¹)*X) =
    if v∈spanRows a then weight (Fintype.card K) (Module.finrank K V) (rowRank a)
    else weight (Fintype.card K) (Module.finrank K V) (rowRank a+1) := by
  have h := rowRank_le_m (imageRows U v) (quotRows U v a)
  rw [weight_one_mul_shift Fintype.one_lt_card (by omega) (h.trans_lt hm)]
  split_ifs with hmem
  · rw [rowRank_quot_mem U v a hv hmem]
  · rw [rowRank_quot_notMem U v a hmem]

theorem average_quotient {m:ℕ} (U:Fin m→Submodule K V) (hm:m<Module.finrank K V) :
    (∑ v:V,if v=0 then 0 else quotientPoly U v) =
      C ((Fintype.card K:ℚ)^(Module.finrank K V)-1)*rowPoly U := by
  unfold quotientPoly rowPoly
  let f (v:V)(a:Rows U):ℚ[X] :=
    (weight (Fintype.card K) (Module.finrank K V-1) (rowRank (quotRows U v a))).comp
      (C ((Fintype.card K:ℚ)⁻¹)*X)
  change (∑v:V,if v=0 then 0 else ∑a:Rows U,f v a) = _
  calc
    _ = ∑v:V,∑a:Rows U,if v=0 then 0 else f v a := by
      apply sum_congr rfl
      intro v _
      by_cases hv:v=0 <;> simp [hv]
    _ = ∑a:Rows U,∑v:V,if v=0 then 0 else f v a := sum_comm
    _ = ∑a:Rows U,C ((Fintype.card K:ℚ)^(Module.finrank K V)-1)*
       weight (Fintype.card K) (Module.finrank K V) (rowRank a) := by
      apply sum_congr rfl
      intro a _
      exact average_linear (spanRows a) ((rowRank_le_m U a).trans_lt hm) (fun v=>f v a)
        (fun v hv=>quotient_term_weight U a hm v hv)
    _ = _ := by rw [mul_sum]

theorem head_weight {m:ℕ} (U:Fin (m+1)→Submodule K V) (hm:m<Module.finrank K V)
    (v:U 0) (hv:(v:V)≠0) (a:Rows (tail U)) :
    weight (Fintype.card K) (Module.finrank K V) (rowRank (consRows U v a)) =
      weight (Fintype.card K) (Module.finrank K V) 1 *
      (weight (Fintype.card K) (Module.finrank K V-1)
        (rowRank (quotRows (tail U) (v:V) a))).comp (C ((Fintype.card K:ℚ)⁻¹)*X) := by
  rw [quotient_term_weight (tail U) a hm (v:V) hv]
  unfold rowRank
  rw [spanRows_cons,rowRank_add_head (tail U)]
  split_ifs <;> rfl

omit [Fintype K] in
theorem sum_over_submodule (S:Submodule K V) (f:V→ℚ[X]) :
    (∑ v:S,f (v:V)) = ∑v:V,if v∈S then f v else 0 := by
  rw [←sum_filter,←sum_subtype_eq_sum_filter]
  congr 1
  ext v
  simp

theorem rowPoly_head {m:ℕ} (U:Fin (m+1)→Submodule K V) (hm:m<Module.finrank K V) :
    rowPoly U = rowPoly (tail U) +
      weight (Fintype.card K) (Module.finrank K V) 1 *
        (∑v:V,if v∈U 0∧v≠0 then quotientPoly (tail U) v else 0) := by
  unfold rowPoly
  rw [sum_rows_cons]
  calc
    _ = ∑v:U 0, if v=0 then rowPoly (tail U) else
        weight (Fintype.card K) (Module.finrank K V) 1*quotientPoly (tail U) (v:V) := by
      apply sum_congr rfl
      intro v _
      by_cases hv:v=0
      · subst v
        simp only [ite_true,rowRank_cons_zero,rowPoly]
      · have hv' : (v:V)≠0 := fun h=>hv (Subtype.ext h)
        rw [ite_eq_right hv, quotientPoly,mul_sum]
        exact sum_congr rfl (fun a _=>head_weight U hm v hv' a)
    _ = (∑v:U 0,if v=0 then rowPoly (tail U) else 0) +
          (∑v:U 0,if v=0 then 0 else weight (Fintype.card K) (Module.finrank K V) 1*quotientPoly (tail U) (v:V)) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hv:v=0 <;> simp [hv]
    _ = rowPoly (tail U) + weight (Fintype.card K) (Module.finrank K V) 1*
          (∑v:U 0,if (v:V)=0 then 0 else quotientPoly (tail U) (v:V)) := by
      congr 1
      · rw [sum_eq_single (0:U 0)]
        · simp
        · intro v _ hv
          simp [hv]
        · simp
      · rw [mul_sum]
        apply sum_congr rfl
        intro v _
        by_cases hv:v=0
        · subst v; simp
        · have hv':(v:V)≠0 := fun h=>hv (Subtype.ext h)
          simp [hv,hv']
    _ = _ := by
      congr 1
      congr 1
      rw [sum_over_submodule (U 0) (fun v => if v=0 then 0 else quotientPoly (tail U) v)]
      apply sum_congr rfl
      intro v _
      by_cases hz:v=0 <;> by_cases hv:v∈U 0 <;> simp [hz,hv]

theorem rowPoly_step {m:ℕ} (U:Fin (m+1)→Submodule K V) (hm:m<Module.finrank K V) :
    C ((Fintype.card K:ℚ)^(Module.finrank K V)-1)*rowPoly U =
      ∑v:V,if v=0 then 0 else
        if v∈U 0 then X*quotientPoly (tail U) v else quotientPoly (tail U) v := by
  rw [rowPoly_head U hm,mul_add,←average_quotient (tail U) hm,←mul_assoc,
    weight_one_mul_den Fintype.one_lt_card (by omega),mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hz:v=0 <;> by_cases hv:v∈U 0 <;> simp [hz,hv]; ring

#print axioms rowPoly_step
end
end QHit
