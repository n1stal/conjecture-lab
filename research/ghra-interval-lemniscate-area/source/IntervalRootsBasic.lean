module
public import IntervalBase

@[expose] public section
noncomputable section
namespace GhRaInterval2026
open Polynomial Finset Real
open scoped BigOperators Classical

private lemma fin_nat_pos {n : ℕ} (i : Fin n) : (0:ℝ)<(n:ℝ) := by
  exact_mod_cast (Nat.zero_lt_of_lt i.isLt)

theorem angle_pos {n : ℕ} (i : Fin n) : 0<angle i := by
  have hn := fin_nat_pos i
  unfold angle
  positivity

theorem angle_lt_pi {n : ℕ} (i : Fin n) : angle i<π := by
  have hn := fin_nat_pos i
  have hi : (i.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  unfold angle
  apply (div_lt_iff₀ (show 0<2*(n:ℝ) by positivity)).mpr
  nlinarith [mul_pos Real.pi_pos (show (0:ℝ)<1 by norm_num),
    mul_nonneg (sub_nonneg.mpr hi) Real.pi_pos.le]

theorem angle_strictMono {n : ℕ} : StrictMono (@angle n) := by
  intro i j hij
  have hn := fin_nat_pos i
  have h : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast (show i.val<j.val from hij)
  unfold angle
  apply div_lt_div_of_pos_right _ (show 0<2*(n:ℝ) by positivity)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  linarith

theorem offset_strictMono {n : ℕ} : StrictMono (@offset n) := by
  intro i j hij
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos i).le (angle_lt_pi j).le
    (angle_strictMono hij)
  unfold offset
  linarith

theorem offset_mono {n : ℕ} {i j : Fin n} (h : i≤j) : offset i≤offset j :=
  offset_strictMono.monotone h

theorem offset_pos {n : ℕ} (i : Fin n) : 0<offset i := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num)
    (angle_lt_pi i).le (angle_pos i)
  rw [Real.cos_zero] at h
  unfold offset
  linarith

theorem offset_lt_four {n : ℕ} (i : Fin n) : offset i<4 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos i).le le_rfl (angle_lt_pi i)
  rw [Real.cos_pi] at h
  unfold offset
  linarith

theorem baseRoot_interval {n : ℕ} (i : Fin n) : intervalRoot (baseRoot i) := by
  refine ⟨-2+offset i, ?_, ?_, rfl⟩
  · linarith [offset_pos i]
  · linarith [offset_lt_four i]

theorem movedRoot_interval {n k : ℕ} (i : Fin n) : intervalRoot (movedRoot k i) := by
  unfold movedRoot
  split_ifs
  · exact ⟨-2, by norm_num, by norm_num, by norm_num⟩
  · exact baseRoot_interval i

theorem baseRoot_injective {n : ℕ} : Function.Injective (@baseRoot n) := by
  intro i j h
  have he : (-2+offset i:ℝ)=-2+offset j := Complex.ofReal_injective h
  exact offset_strictMono.injective (by linarith)

theorem offset_half_sin {n : ℕ} (i : Fin n) : offset i=4*(Real.sin (angle i/2))^2 := by
  have h := Real.cos_two_mul_eq_one_sub (angle i/2)
  rw [show 2*(angle i/2)=angle i by ring] at h
  unfold offset
  rw [h]
  ring

theorem offset_lower {n : ℕ} (i : Fin n) :
    ((i.val+1:ℕ):ℝ)^2/(n:ℝ)^2≤offset i := by
  have hn := fin_nat_pos i
  have hx : 0≤angle i/2 := by linarith [angle_pos i]
  have hxp : angle i/2≤π/2 := by linarith [angle_lt_pi i]
  have hs := Real.mul_le_sin hx hxp
  have he : 2/π*(angle i/2)=(2*(i.val:ℝ)+1)/(2*(n:ℝ)) := by
    unfold angle
    field_simp [Real.pi_ne_zero, hn.ne'] <;> ring
  rw [he] at hs
  have h1 : ((i.val+1:ℕ):ℝ)/(n:ℝ)≤2*Real.sin (angle i/2) := by
    have h2 : ((i.val+1:ℕ):ℝ)/(n:ℝ)≤2*((2*(i.val:ℝ)+1)/(2*(n:ℝ))) := by
      push_cast
      have hi : 0≤(i.val:ℝ) := by positivity
      field_simp [hn.ne'] <;> linarith
    linarith
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hsq := (sq_le_sq₀ (show 0≤((i.val+1:ℕ):ℝ)/(n:ℝ) by positivity)
    (show 0≤2*Real.sin (angle i/2) by positivity)).mpr h1
  rw [div_pow, mul_pow] at hsq
  rw [offset_half_sin]
  norm_num at hsq ⊢
  exact hsq

theorem offset_upper {n : ℕ} (i : Fin n) :
    offset i≤π^2*((i.val+1:ℕ):ℝ)^2/(n:ℝ)^2 := by
  have hn := fin_nat_pos i
  have hx : 0≤angle i/2 := by linarith [angle_pos i]
  have hs := Real.sin_le hx
  have hxp : angle i/2≤π := by linarith [angle_lt_pi i,Real.pi_pos]
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hx hxp
  have hA : angle i≤π*((i.val+1:ℕ):ℝ)/(n:ℝ) := by
    unfold angle
    push_cast
    have hi : 0≤(i.val:ℝ) := by positivity
    field_simp [hn.ne'] <;> nlinarith [Real.pi_pos]
  have hh : 2*Real.sin (angle i/2)≤π*((i.val+1:ℕ):ℝ)/(n:ℝ) := by linarith
  have hsq := (sq_le_sq₀ (show 0≤2*Real.sin (angle i/2) by positivity)
    (show 0≤π*((i.val+1:ℕ):ℝ)/(n:ℝ) by positivity)).mpr hh
  rw [offset_half_sin]
  simpa only [mul_pow,div_pow,show (2:ℝ)^2=4 by norm_num] using hsq

end GhRaInterval2026
