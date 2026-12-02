module
public import UniversalCount

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

theorem specialization_integer (μ:YoungDiagram) (t:ℤ) :
    ∃ z:ℤ,(schurSpecialization μ).eval (t:ℚ)=z := by
  refine ⟨∑ T:Standard μ,Ring.choose (t+(μ.card:ℤ)-(desc μ T:ℤ)) μ.card,?_⟩
  unfold schurSpecialization
  rw [Polynomial.eval_finsetSum,Int.cast_sum]
  apply sum_congr rfl
  intro T _
  unfold B
  rw [FMPAlgebra.chooseP_eval]
  have h := Ring.map_choose (Int.castRingHom ℚ) (t+(μ.card:ℤ)-(desc μ T:ℤ)) μ.card
  change ((Ring.choose (t+(μ.card:ℤ)-(desc μ T:ℤ)) μ.card : ℤ):ℚ)=
    Ring.choose (((t+(μ.card:ℤ)-(desc μ T:ℤ)):ℤ):ℚ) μ.card at h
  push_cast at h ⊢
  convert h.symm using 2
  ring

theorem specialization_degree (μ:YoungDiagram) :
    (schurSpecialization μ).natDegree=μ.card := by
  rw [specialization_eq_descPoly]
  have hupper:(descentPoly μ.card (descFun μ)).natDegree≤μ.card:=by
    unfold descentPoly
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [B_deg]
  have hcoeff:=descent_top_coeff μ.card (descFun μ)
  have hpositive:0<(fcount μ:ℚ):=by exact_mod_cast fcount_pos μ
  have hnonzero:(descentPoly μ.card (descFun μ)).coeff μ.card≠0:=by
    rw [hcoeff]
    exact (mul_pos hpositive (by positivity)).ne'
  exact le_antisymm hupper (le_natDegree_of_ne_zero hnonzero)

theorem label_card_all (μ:YoungDiagram) (T:Standard μ) (x:ℕ) :
    Fintype.card (Labels μ T (x+1))=(x+μ.card-desc μ T).choose μ.card := by
  by_cases h:desc μ T<x+1
  · rw [label_card μ T (x+1) h]
    congr 1
    omega
  · have hb:=desc_bound_total μ T
    have hpos:0<μ.card:=by omega
    have he : IsEmpty (Labels μ T (x+1)) := ⟨fun g=>by
      let k:Fin μ.card:=⟨μ.card-1,by omega⟩
      have hle:=prefix_le_label g k
      have hlast:prefixDesc μ T k=desc μ T:=prefix_end μ T hpos
      have hi: (g.val k).val<x+1:=(g.val k).isLt
      omega⟩
    rw [Fintype.card_eq_zero_iff.mpr he,Nat.choose_eq_zero_of_lt (by omega)]

theorem specialization_eval_all (μ:YoungDiagram) (x:ℕ) :
    (schurSpecialization μ).eval (x:ℚ)=Nat.card (MathlibSSYT μ (x+1)) := by
  rw [Nat.card_congr (mathlibSSYTEquiv μ (x+1)),Nat.card_eq_fintype_card]
  classical
  rw [Fintype.card_congr (tableauEquiv μ (x+1)),Fintype.card_sigma]
  simp only [schurSpecialization,eval_finsetSum,Nat.cast_sum]
  apply sum_congr rfl
  intro T _
  rw [label_card_all]
  unfold B
  rw [FMPAlgebra.chooseP_eval]
  have hd:=desc_bound_total μ T
  have he:((x:ℚ)+((μ.card:ℚ)+-(desc μ T:ℚ)))=((x+μ.card-desc μ T:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add]
    ring
  push_cast
  rw [he,Ring.choose_natCast]

#print axioms specialization_eval_all
#print axioms specialization_integer
#print axioms specialization_degree
end BrentiHilbert
