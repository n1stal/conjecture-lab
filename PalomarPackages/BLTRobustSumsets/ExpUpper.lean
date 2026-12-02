module
public import ExpMoments
public import RobustMinimum
public import Mathlib.Data.Finset.Union
@[expose] public section

open scoped BigOperators
namespace RobustSumset

def lowImage (k:ℕ)(C:Finset (Word 2 (12*k))) : Finset (Word 3 (12*k)) :=
  C.biUnion (fun y=>(lowWords k y).image (fun x=>bitSum x y))

theorem bitSumset_split (k:ℕ)(C:Finset (Word 2 (12*k))) :
    bitSumset Finset.univ C ⊆ highWords k ∪ lowImage k C := by
  intro w hw
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hw
  have hy := (Finset.mem_product.mp hp).2
  by_cases h : 5*k≤ternaryOnes (bitSum x y)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨y,hy,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
    rw [←bitSum_ones x y]
    omega

theorem lowImage_card (k:ℕ)(C:Finset (Word 2 (12*k))):
    ((lowImage k C).card:ℝ) ≤ (C.card:ℝ)*((6/7:ℝ)^k*(2:ℝ)^(12*k)) := by
  calc
    ((lowImage k C).card:ℝ) ≤ ∑ y∈C, (((lowWords k y).image (fun x=>bitSum x y)).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=C) (t:=fun y=>(lowWords k y).image (fun x=>bitSum x y)))
    _ ≤ ∑ y∈C, ((6/7:ℝ)^k*(2:ℝ)^(12*k)) := by
      apply Finset.sum_le_sum
      intro y _
      have hi : (((lowWords k y).image (fun x=>bitSum x y)).card:ℝ) ≤ ((lowWords k y).card:ℝ) := by exact_mod_cast Finset.card_image_le
      exact hi.trans (low_exp k y)
    _ = _ := by simp

theorem upper_bits_exp (k:ℕ)(C:Finset (Word 2 (12*k))):
    ((bitSumset Finset.univ C).card:ℝ) ≤
      (6/7:ℝ)^k*((3:ℝ)^(12*k)+(C.card:ℝ)*(2:ℝ)^(12*k)) := by
  have h₁ : ((bitSumset Finset.univ C).card:ℝ) ≤ ((highWords k).card:ℝ)+((lowImage k C).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card (bitSumset_split k C)).trans (Finset.card_union_le _ _)
  have h₂ := high_exp k
  have h₃ := lowImage_card k C
  linarith only [h₁,h₂,h₃]

theorem cube_upper_exp (k:ℕ)(C:Finset ℤ)(hC:C⊆cube (12*k)):
    ((sumset (cube (12*k)) C).card:ℝ) ≤
      (6/7:ℝ)^k*((3:ℝ)^(12*k)+(C.card:ℝ)*(2:ℝ)^(12*k)) := by
  have h:=upper_bits_exp k (wordPreimage (d:=12*k) C)
  rw [wordPreimage_card C hC] at h
  conv_lhs => rw [←wordPreimage_image C hC,cube,wordSum_card]
  exact h

end RobustSumset
