module
public import IntervalBase
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace GhRaInterval2026
open Polynomial Finset
open scoped BigOperators Classical

/-- Exact norm-square of a displacement by a real scalar. -/
theorem real_displacement_square (w:ℂ) (d:ℝ) :
    ‖w-(d:ℂ)‖^2=‖w‖^2-2*d*w.re+d^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

theorem real_displacement_pos {w:ℂ} {d:ℝ} (hr:0<‖w‖)
    (hd0:0≤d) (hd:d≤‖w‖/16) : 0<‖w-(d:ℂ)‖ := by
  have ht:‖w‖≤‖w-(d:ℂ)‖+d:=by
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd0]
      using norm_add_le (w-(d:ℂ)) (d:ℂ)
  linarith

/-- The forward cone amplifies each relocated factor by a definite amount. -/
theorem factor_forward {w:ℂ} {d:ℝ} (hr:0<‖w‖)
    (hd0:0≤d) (hd:d≤‖w‖/16) (hcone:‖w‖/2≤w.re) :
    1+d/(4*‖w‖)≤‖w‖/‖w-(d:ℂ)‖ := by
  let r:=‖w‖
  let e:=d/r
  have hre:0<r:=hr
  have he:0≤e:=div_nonneg hd0 hre.le
  have hd2:d^2≤r*d/2:=by
    have h:d≤r/2:=by dsimp [r] at *; linarith
    nlinarith [mul_le_mul_of_nonneg_right h hd0]
  have hs:‖w-(d:ℂ)‖^2≤r^2*(1-e/2):=by
    have hsq:‖w-(d:ℂ)‖^2≤r^2-r*d/2:=by
      rw [real_displacement_square]
      change ‖w‖^2-2*d*w.re+d^2 ≤ ‖w‖^2-‖w‖*d/2
      nlinarith [mul_le_mul_of_nonneg_left hcone hd0]
    have hid:r^2*(1-e/2)=r^2-r*d/2:=by
      dsimp [e]
      field_simp [hre.ne'] <;> ring
    simpa only [hid] using hsq
  have hpol:(1+e/4)^2*(1-e/2)≤1:=by
    nlinarith [sq_nonneg e,mul_nonneg (sq_nonneg e) he]
  have hmul:((1+e/4)*‖w-(d:ℂ)‖)^2≤r^2:=calc
    _ = (1+e/4)^2*‖w-(d:ℂ)‖^2:=by ring
    _ ≤ (1+e/4)^2*(r^2*(1-e/2)):=mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = r^2*((1+e/4)^2*(1-e/2)):=by ring
    _ ≤ r^2*1:=mul_le_mul_of_nonneg_left hpol (sq_nonneg _)
    _ = r^2:=by ring
  have ha:0≤(1+e/4)*‖w-(d:ℂ)‖:=by
    apply mul_nonneg
    · linarith
    · exact norm_nonneg _
  have hkey:= (sq_le_sq₀ ha hre.le).1 hmul
  have hden:=real_displacement_pos hr hd0 hd
  have hf:1+d/(4*r)=1+e/4:=by dsimp [e]; field_simp [hre.ne'] <;> ring
  change 1+d/(4*r)≤r/‖w-(d:ℂ)‖
  rw [hf]
  exact (le_div_iff₀ hden).2 hkey

/-- In every direction, each correction loses at most the fixed factor 16/17. -/
theorem factor_uniform {w:ℂ} {d:ℝ} (hr:0<‖w‖)
    (hd0:0≤d) (hd:d≤‖w‖/16) :
    (16/17:ℝ)≤‖w‖/‖w-(d:ℂ)‖ := by
  have hu:‖w-(d:ℂ)‖≤‖w‖+d:=by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd0]
      using norm_sub_le w (d:ℂ)
  apply (le_div_iff₀ (real_displacement_pos hr hd0 hd)).2
  linarith

/-- Finite nonnegative Bernoulli product with possibly unequal factors. -/
theorem one_add_sum_le_product {ι:Type*} (s:Finset ι) (f:ι→ℝ)
    (h:∀i∈s,0≤f i) :
    1+∑ i∈s,f i≤∏ i∈s,(1+f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa:=h a (mem_insert_self _ _)
    have hs:∀i∈s,0≤f i:=fun i hi=>h i (mem_insert_of_mem hi)
    have ht:=ih hs
    simp only [sum_insert ha,prod_insert ha]
    have hsum:0≤∑ i∈s,f i:=sum_nonneg hs
    calc
      _ ≤ (1+f a)*(1+∑ i∈s,f i):=by
        nlinarith [mul_nonneg hfa hsum]
      _ ≤ (1+f a)*∏ i∈s,(1+f i):=mul_le_mul_of_nonneg_left ht (by linarith)

def correction (n k:ℕ) (z:ℂ) : ℝ :=
  ∏ i∈movedIndices n k, ‖z+2‖/‖z+2-(offset i:ℂ)‖

theorem correction_nonneg (n k:ℕ) (z:ℂ) : 0≤correction n k z := by
  unfold correction
  exact prod_nonneg (fun i _=>div_nonneg (norm_nonneg _) (norm_nonneg _))

theorem correction_forward {n k:ℕ} {z:ℂ} (hr:0<‖z+2‖)
    (hd0:∀i∈movedIndices n k,0≤offset i)
    (hd:∀i∈movedIndices n k,offset i≤‖z+2‖/16)
    (hcone:‖z+2‖/2≤(z+2).re) :
    (∑ i∈movedIndices n k,offset i)/(4*‖z+2‖)≤correction n k z := by
  let s:=movedIndices n k
  let f:Fin n→ℝ:=fun i=>offset i/(4*‖z+2‖)
  have hf:∀i∈s,0≤f i:=fun i hi=>div_nonneg (hd0 i hi) (by positivity)
  change (∑ i∈s,offset i)/(4*‖z+2‖)≤ ∏ i∈s, ‖z+2‖/‖z+2-(offset i:ℂ)‖
  rw [Finset.sum_div]
  change (∑ i∈s,f i)≤∏ i∈s, ‖z+2‖/‖z+2-(offset i:ℂ)‖
  calc
    _ ≤ 1+∑ i∈s,f i:=by linarith
    _ ≤ ∏ i∈s,(1+f i):=one_add_sum_le_product s f hf
    _ ≤ _:=Finset.prod_le_prod₀ (fun i hi=>by linarith [hf i hi])
        (fun i hi=>factor_forward hr (hd0 i hi) (hd i hi) hcone)

theorem correction_uniform {n k:ℕ} {z:ℂ} (hr:0<‖z+2‖)
    (hd0:∀i∈movedIndices n k,0≤offset i)
    (hd:∀i∈movedIndices n k,offset i≤‖z+2‖/16) :
    (16/17:ℝ)^(movedIndices n k).card≤correction n k z := by
  unfold correction
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _=>by norm_num)
  intro i hi
  exact factor_uniform hr (hd0 i hi) (hd i hi)

end GhRaInterval2026
