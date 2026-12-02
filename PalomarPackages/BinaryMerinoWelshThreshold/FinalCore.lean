module
public import Sanitize
@[expose] public section
namespace BinaryMW
open Finset Module Submodule Classical
noncomputable section

theorem axis_product_bound (A:Columns (3*m) (2*m)) (hV:span F (Set.range A)=⊤) {x y:ℝ}
    (hy:2≤y) (hx:0≤x) (hxy:x=y ∨ (x≤2 ∧ y=2))
    (hL:liftAxis A y≤64*(growth y)^m)(hR:rightAxis A y≤64*(growth y)^(2*m)) :
    tutte (doubled A) x 0*tutte (doubled A) 0 x≤4096*(growth y)^(3*m) := by
  have hg:0≤growth y:=le_trans (by norm_num) (growth_ge_eight hy)
  have hL':|tutte (doubled A) x 0|≤64*(growth y)^m:=by
    rcases hxy with rfl|⟨hx2,hy2⟩
    · exact (left_axis_bound A hV (by linarith)).trans hL
    · subst y
      have h:=small_left A hV hx hx2
      have he:growth 2=8:=by norm_num[growth]
      rw [he,pow_mul] at *
      norm_num at h
      have hn:0≤(8:ℝ)^m:=by positivity
      linarith
  have hR':|tutte (doubled A) 0 x|≤64*(growth y)^(2*m):=by
    rcases hxy with rfl|⟨hx2,hy2⟩
    · exact (right_axis_bound A hV (by linarith)).trans hR
    · subst y
      have h:=small_right A hx hx2
      have he:growth 2=8:=by norm_num[growth]
      rw [he]
      have hc:(2:ℝ)^(2*(3*m))=8^(2*m):=by rw [show 2*(3*m)=3*(2*m) by omega,pow_mul];norm_num
      rw [hc] at h
      have hn:0≤(8:ℝ)^(2*m):=by positivity
      linarith
  calc
    _ ≤ |tutte (doubled A) x 0*tutte (doubled A) 0 x|:=le_abs_self _
    _ ≤ (64*(growth y)^m)*(64*(growth y)^(2*m)):=by
      rw [abs_mul]
      exact mul_le_mul hL' hR' (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm,←pow_add,show m+2*m=3*m by omega];norm_num

theorem bases_lower_square (A:Columns (3*m) (2*m))(hV:span F (Set.range A)=⊤)
    (hB:((3*m).choose (2*m):ℝ)/8≤fullBases A):
    ((2:ℝ)^(2*m)*((3*m).choose (2*m):ℝ)/8)^2≤(tutte (doubled A) 1 1)^2 := by
  have h:=doubled_bases_lower A hV
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = (2:ℝ)^(2*m)*(((3*m).choose (2*m):ℝ)/8):=by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ _ := h

end
end BinaryMW
