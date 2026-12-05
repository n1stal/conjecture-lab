module
public import CesaroChebWeights
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro
open Polynomial Finset Real
open scoped BigOperators Classical

theorem chebAngle_abs_difference {n : ℕ} (i j : Fin n) :
    |chebAngle i-chebAngle j| = Real.pi* |(i.val:ℝ)-(j.val:ℝ)| /(n:ℝ) := by
  unfold chebAngle
  rw [← sub_div,←sub_mul,abs_div,abs_mul,abs_of_pos Real.pi_pos,
    abs_of_nonneg (show 0≤(n:ℝ) by positivity)]
  rw [show (i.val:ℝ)+1/2-((j.val:ℝ)+1/2)=(i.val:ℝ)-(j.val:ℝ) by ring]
  rw [mul_comm]

theorem cheb_near_count {n k : ℕ} (theta : ℝ) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => |theta-chebAngle i| < Real.pi*(k:ℝ)/(n:ℝ))).card ≤ 4*k+1 := by
  let T := (Finset.univ : Finset (Fin n)).filter
    (fun i => |theta-chebAngle i| < Real.pi*(k:ℝ)/(n:ℝ))
  change T.card ≤ _
  by_cases he : T.Nonempty
  · obtain ⟨i0,hi0⟩:=he
    have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i0.isLt)
    have h0 := (Finset.mem_filter.mp hi0).2
    have hsub : T.image Fin.val ⊆ Finset.Icc (i0.val-2*k) (i0.val+2*k) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
      have hi' := (Finset.mem_filter.mp hi).2
      have habs : |chebAngle i-chebAngle i0| ≤
          |theta-chebAngle i| + |theta-chebAngle i0| := by
        have h := abs_sub_le (chebAngle i) theta (chebAngle i0)
        rwa [abs_sub_comm (chebAngle i) theta] at h
      have hh : |chebAngle i-chebAngle i0| < 2*(Real.pi*(k:ℝ)/(n:ℝ)) := by linarith
      rw [chebAngle_abs_difference] at hh
      have hcast : |(i.val:ℝ)-(i0.val:ℝ)| < 2*(k:ℝ) := by
        have h' := (div_lt_iff₀ hn).mp hh
        have heq : (2*(Real.pi*(k:ℝ)/(n:ℝ)))*(n:ℝ)=Real.pi*(2*(k:ℝ)) := by
          field_simp [hn.ne']
        rw [heq] at h'
        exact lt_of_mul_lt_mul_left h' Real.pi_pos.le
      have hb := abs_lt.mp hcast
      have h1 : i.val < i0.val+2*k := by exact_mod_cast (show (i.val:ℝ)<(i0.val:ℝ)+2*(k:ℝ) by linarith)
      have h2 : i0.val < i.val+2*k := by exact_mod_cast (show (i0.val:ℝ)<(i.val:ℝ)+2*(k:ℝ) by linarith)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rw [←Finset.card_image_of_injective T Fin.val_injective]
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · have hzero : T.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    rw [hzero]
    omega

theorem cheb_leb_bound (n : ℕ) (x : Domain) :
    leb (chebRow n) x ≤ 100*((n.sqrt:ℝ)+1) := by
  by_cases hn0 : n=0
  · subst n
    simp [leb]
  have hn : 0<n := Nat.pos_of_ne_zero hn0
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let theta := Real.arccos (x:ℝ)
  have ht0 : 0≤theta := Real.arccos_nonneg _
  have ht1 : theta≤Real.pi := Real.arccos_le_pi _
  have hx : Real.cos theta=(x:ℝ) := Real.cos_arccos x.property.1 x.property.2
  let k := n.sqrt+1
  have hk : 0<k := by dsimp [k]; omega
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  let T := (Finset.univ : Finset (Fin n)).filter
    (fun i => |theta-chebAngle i| < Real.pi*(k:ℝ)/(n:ℝ))
  let f : Fin n → ℝ := fun i => |(cardPoly (chebRow n) i).eval (Real.cos theta)|
  have hc : T.card ≤ 4*k+1 := cheb_near_count theta
  have hsub : T ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hN : (∑ i ∈ T,f i) ≤ (T.card:ℝ)*Real.pi := by
    calc
      _ ≤ ∑ i ∈ T,Real.pi := Finset.sum_le_sum (fun i _ => cheb_weight_bound i ht0 ht1)
      _ = _ := by simp
  have hF : (∑ i ∈ (Finset.univ : Finset (Fin n)) \ T,f i) ≤
    (((Finset.univ : Finset (Fin n)) \ T).card:ℝ)/(k:ℝ) := by
    calc
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)) \ T,1/(k:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : ¬ |theta-chebAngle i| < Real.pi*(k:ℝ)/(n:ℝ) := by
          intro h
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
        exact cheb_weight_far i ht0 ht1 hk (le_of_not_gt hi')
      _ = _ := by simp [div_eq_mul_inv]
  have hcardF : ((Finset.univ : Finset (Fin n)) \ T).card ≤ n := by
    simpa using Finset.card_le_card (Finset.sdiff_subset (s:=(Finset.univ : Finset (Fin n))) (t:=T))
  have hsq : (n:ℝ)<(k:ℝ)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hnk : (n:ℝ)/(k:ℝ) ≤ k := (div_le_iff₀ hkR).2 (by nlinarith)
  unfold leb
  rw [←hx]
  change (∑i,f i)≤_
  rw [← Finset.sum_sdiff hsub]
  have hcR : (T.card:ℝ)≤4*(k:ℝ)+1 := by exact_mod_cast hc
  have hcardFR : (((Finset.univ : Finset (Fin n)) \ T).card:ℝ)≤n := by exact_mod_cast hcardF
  have hg1 := hF.trans ((div_le_div_of_nonneg_right hcardFR hkR.le).trans hnk)
  have hg2 := hN.trans (mul_le_mul_of_nonneg_right hcR Real.pi_pos.le)
  have hkEq : (k:ℝ) = (n.sqrt:ℝ)+1 := by simp [k]
  rw [←hkEq]
  nlinarith [Real.pi_le_four, mul_le_mul_of_nonneg_left Real.pi_le_four
    (show 0≤4*(k:ℝ)+1 by positivity)]

#print axioms cheb_leb_bound
end Erdos1991Cesaro
