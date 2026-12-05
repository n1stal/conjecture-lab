module
public import FYBase
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset
open scoped BigOperators Classical

theorem avgR_sum {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avgR (fun x => ∑ y, f x y) = ∑ y, avgR (fun x => f x y) := by
  rw [avgR, Finset.sum_comm]
  simp [avgR, div_eq_mul_inv, Finset.sum_mul]

theorem avgR_div {X : Type*} [Fintype X] (f : X → ℝ) (r : ℝ) :
    avgR (fun x => f x / r) = avgR f / r := by
  simp [avgR, div_eq_mul_inv, ← Finset.sum_mul]; ring

theorem avgR_pair {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
   avgR (fun x => avgR (f x)) = avgR (fun p : X × Y => f p.1 p.2) := by
  simp only [avgR, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul]
  ring

def pairEquiv {K : Type*} [Field K] (n : ℕ) (a b : K) (hab : a ≠ b) :
    V K n × V K n ≃ V K n × V K n where
  toFun p := (p.1 + a • p.2, p.1+b • p.2)
  invFun p := (p.1 - a • ((b-a)⁻¹ • (p.2-p.1)), (b-a)⁻¹ • (p.2-p.1))
  left_inv p := by
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> funext j <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
      field_simp [sub_ne_zero.mpr hab.symm] <;> ring
  right_inv p := by
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> funext j <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
      field_simp [sub_ne_zero.mpr hab.symm] <;> ring

theorem independent_pair_mean {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (a b : K) (hab : a ≠ b) (f h : V K n → ℝ) :
    avgR (fun u => avgR (fun v => f (u+a•v)*h (u+b•v))) = avgR f * avgR h := by
  let e := pairEquiv n a b hab
  rw [avgR_pair]
  change avgR (fun p => f (e p).1 * h (e p).2) = _
  calc
    _ = avgR (fun p : V K n × V K n => f p.1 * h p.2) := by
      unfold avgR
      rw [e.sum_comp (fun p => f p.1 * h p.2)]
    _ = avgR (fun u => avgR (fun v => f u * h v)) := (avgR_pair (fun (u v : V K n) => f u * h v)).symm
    _ = _ := by
      simp_rw [avgR_mul_left]
      simp only [mul_comm (f _) (avgR h)]
      rw [avgR_mul_left, mul_comm]

theorem max_product_bound {J : Type*} [Fintype J] [Nonempty J] (h : J → ℝ)
    (hn : ∀ i, 0 ≤ h i) (other : J → J) :
    (∏ j, h j) ≤ ∑ j, h (other j) * h j ^ (Fintype.card J - 1) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (univ : Finset J) h univ_nonempty
  have hp := Finset.prod_le_prod₀ (s:=univ.erase (other j)) (fun l _ => hn l)
      (fun l _ => hj l (mem_univ l))
  calc
    (∏ l, h l) = h (other j) * ∏ l ∈ univ.erase (other j), h l :=
      (Finset.mul_prod_erase _ _ (mem_univ (other j))).symm
    _ ≤ h (other j) * h j ^ (Fintype.card J - 1) := by
      apply mul_le_mul_of_nonneg_left _ (hn _)
      simpa [Finset.card_erase_of_mem] using hp
    _ ≤ _ := Finset.single_le_sum (f:=fun i => h (other i) * h i ^ (Fintype.card J - 1)) (fun l _ => mul_nonneg (hn _) (pow_nonneg (hn _) _)) (mem_univ j)

theorem moments_first {X : Type*} [Fintype X] [Nonempty X] (g : X → ℝ)
    (hs : avgR (fun x => g x ^ 2) = 1) : avgR g ≤ 1 := by
  have h := avgR_mono (f:=(fun x => 2 * g x)) (g:=fun x => 1 + g x^2)
      (fun x => by nlinarith [sq_nonneg (g x - 1)])
  rw [avgR_mul_left, avgR_add, avgR_const, hs] at h
  linarith

theorem moments_trunc {X : Type*} [Fintype X] (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hs : avgR (fun x => g x^2) = 1)
    (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : 1 ≤ r) :
    avgR (fun x => g x^(m-1)) ≤ r^(m-3) + avgR (fun x => g x^m)/r := by
  have hrp : 0 < r := by linarith
  have h := avgR_mono (f:=(fun x => g x^(m-1)))
      (g:=fun x => r^(m-3)*g x^2 + g x^m/r) fun x => by
        by_cases hx : g x ≤ r
        · have he : m-1 = (m-3)+2 := by omega
          rw [he, pow_add]
          apply le_add_of_le_of_nonneg
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg x) hx _) (sq_nonneg _)
          · exact div_nonneg (pow_nonneg (hg x) _) hrp.le
        · apply le_add_of_nonneg_of_le
          · positivity
          · apply (le_div_iff₀ hrp).mpr
            calc
              _ ≤ g x^(m-1) * g x := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (pow_nonneg (hg x) _)
              _ = g x^m := by rw [← pow_succ]; congr 1; omega
  rw [avgR_add, avgR_mul_left, avgR_div, hs, mul_one] at h
  exact h

theorem slopeProduct_le {K J : Type*} [Field K] [Fintype K] [Fintype J] {n : ℕ}
    (s : J → K) (hsep : ∀ j, ∃ i, s i ≠ s j) (hm : 3 ≤ Fintype.card J)
    (g : V K n → ℝ) (hg : ∀ u, 0 ≤ g u) (hs : avgR (fun u => g u^2) = 1)
    (r : ℝ) (hr : 1 ≤ r) :
    avgR (fun u => avgR (fun v => ∏ i, g (u + s i • v))) ≤
      (Fintype.card J : ℝ) * (r^(Fintype.card J-3) + avgR (fun u => g u^(Fintype.card J))/r) := by
  classical
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  choose other hother using hsep
  let m := Fintype.card J
  have hm1 := moments_first g hs
  have hmt := moments_trunc g hg hs m hm r hr
  have hm0 : 0 ≤ avgR (fun u => g u^(m-1)) := avgR_nonneg fun u => pow_nonneg (hg u) _
  calc
    _ ≤ avgR (fun u => avgR (fun v =>
          ∑ i, g (u+s (other i)•v) * g (u+s i•v)^(m-1))) :=
        avgR_mono fun u => avgR_mono fun v =>
          max_product_bound (fun i => g (u+s i•v)) (fun _ => hg _) other
    _ = ∑ i : J, avgR g * avgR (fun u => g u^(m-1)) := by
          simp_rw [avgR_sum, independent_pair_mean _ _ (hother _) g (fun u => g u^(m-1))]
    _ ≤ ∑ _i : J, (r^(m-3) + avgR (fun u => g u^m)/r) := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_of_le_one_left hm0 hm1).trans hmt
    _ = _ := by simp [m, nsmul_eq_mul, mul_add]

end FYGeneric
