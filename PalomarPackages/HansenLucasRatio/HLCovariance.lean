module
public import HLLift

@[expose] public section
namespace HL
open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

noncomputable def covScaled (n r i j : ℕ) : ℝ :=
  (n:ℝ)*(∑ v ∈ range n, suffix r i v * suffix r j v)
  -(∑ v ∈ range n, suffix r i v)*(∑ v ∈ range n, suffix r j v)

lemma sum_sq_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, ∑ j ∈ s, f i*f j := by
  rw [pow_two, sum_mul]
  simp_rw [mul_sum]

lemma norm_lift (n r : ℕ) (y : ℕ → ℝ) :
    normN n (lift n r y) =
      ∑ i ∈ range n, ∑ j ∈ range n, y i*y j*(∑ v ∈ range n, suffix r i v*suffix r j v) := by
  unfold normN lift
  simp_rw [sum_sq_exp]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  ring

lemma mass_lift (n r : ℕ) (y : ℕ → ℝ) :
    mass n (lift n r y) = ∑ i ∈ range n, y i*(∑ v ∈ range n, suffix r i v) := by
  unfold mass lift
  rw [sum_comm]
  simp_rw [mul_sum]

lemma variance_lift (n r : ℕ) (y : ℕ → ℝ) :
    variance n (lift n r y) =
      ∑ i ∈ range n, ∑ j ∈ range n, covScaled n r i j*y i*y j := by
  rw [variance,norm_lift,mass_lift,sum_sq_exp]
  simp_rw [mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  unfold covScaled
  have hA : (∑ v ∈ range n, (n:ℝ)*(y i*y j*(suffix r i v*suffix r j v))) =
      (n:ℝ)*y i*y j*(∑ v ∈ range n,suffix r i v*suffix r j v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    ring
  have hB : (∑ v ∈ range n, (∑ w ∈ range n,y i*suffix r i w)*(y j*suffix r j v)) =
      y i*y j*(∑ w ∈ range n,suffix r i w)*(∑ v ∈ range n,suffix r j v) := by
    simp only [← mul_sum]
    ring
  rw [hA,hB]
  ring

lemma variance_bound (n r : ℕ) (y : ℕ → ℝ) (B : ℝ) (hB : 0≤B)
    (hcov : (∑ i ∈ range n, ∑ j ∈ range n, (covScaled n r i j)^2) ≤ B^2) :
    variance n (lift n r y) ≤ B*normN n y := by
  have h := sum_mul_sq_le_sq_mul_sq ((range n) ×ˢ (range n))
    (fun ij : ℕ×ℕ=>covScaled n r ij.1 ij.2) (fun ij=>y ij.1*y ij.2)
  simp_rw [sum_product] at h
  have hc : (∑ i ∈ range n, ∑ j ∈ range n, covScaled n r i j*(y i*y j)) =
      variance n (lift n r y) := by
    rw [variance_lift]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  have hn : (∑ i ∈ range n, ∑ j ∈ range n, (y i*y j)^2) = (normN n y)^2 := by
    rw [normN,sum_sq_exp]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [hc,hn] at h
  have h2 := h.trans (mul_le_mul_of_nonneg_right hcov (sq_nonneg (normN n y)))
  have hn0 : 0≤normN n y := sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith [mul_nonneg hB hn0]

end HL
