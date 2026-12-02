module
public import CountTail
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace RobustSumset
open Finset
open scoped BigOperators

theorem upper_bits (d:ℕ)(C:Finset (Word 2 d))(hd:0<d) :
    ((bitSumset Finset.univ C).card:ℝ) ≤ (3:ℝ)^d*32/d +
      C.card*(2:ℝ)^d*36/d := by
  classical
  let B := fun y:Word 2 d=>(lowSumOnes y).image (fun x=>bitSum x y)
  have hsub : bitSumset univ C ⊆ highOnes d ∪ C.biUnion B := by
    intro z hz
    obtain ⟨⟨x,y⟩,hm,rfl⟩:=mem_image.mp hz
    have hy := (mem_product.mp hm).2
    by_cases h:5*(d:ℝ)/12≤oneCount (bitSum x y)
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨y,hy,mem_image.mpr ⟨x,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩
  have hcu := (card_le_card hsub).trans (card_union_le _ _)
  have hreal : ((bitSumset univ C).card:ℝ) ≤ (highOnes d).card+(C.biUnion B).card := by exact_mod_cast hcu
  have hb : ((C.biUnion B).card:ℝ)≤∑ y∈C, ((B y).card:ℝ) := by
    exact_mod_cast (card_biUnion_le : (C.biUnion B).card≤∑ y∈C,(B y).card)
  have hsum : (∑ y∈C, ((B y).card:ℝ)) ≤ ∑ _y∈C,(2:ℝ)^d*36/d := by
    apply sum_le_sum
    intro y _
    have hy : ((B y).card:ℝ)≤(lowSumOnes y).card := by
      exact_mod_cast (card_image_le : (B y).card≤(lowSumOnes y).card)
    exact hy.trans (lowSumOnes_card d y hd)
  have he : (∑ _y∈C,(2:ℝ)^d*36/d)=(C.card:ℝ)*(2:ℝ)^d*36/d := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he] at hsum
  linarith [highOnes_card d hd]

#print axioms upper_bits
end RobustSumset
