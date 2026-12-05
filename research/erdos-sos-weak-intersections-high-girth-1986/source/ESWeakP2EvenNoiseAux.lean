module
public import ESWeakP2EvenPredicate
public import ESWeakP2Inclusion
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 400000

theorem noiseEvent_congr (p : Fin n→ℚ) (P Q : Bits n→Prop) [DecidablePred P] [DecidablePred Q]
    (he : ∀y, P y ↔ Q y) : probNoise p P = probNoise p Q := by
  classical
  unfold probNoise
  apply sum_congr rfl
  intro y _
  by_cases h : P y
  · simp [h,(he y).mp h]
  · have hn : ¬Q y := fun hq=>h ((he y).mpr hq)
    simp [h,hn]

theorem noiseExists_univ {ι : Type*} [Fintype ι] (p : Fin n→ℚ)
    (hp : ∀i,0≤p i ∧ p i≤1) (P : ι→Bits n→Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred (fun y=>∃i,P i y)] :
    probNoise p (fun y=>∃i,P i y) ≤ ∑i,probNoise p (P i) := by
  classical
  unfold probNoise
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro y _
  have hn (j : ι) : 0≤(if P j y then noiseMass p y else 0) := by
    split <;> first | exact noiseMass_nonneg hp y | exact le_rfl
  by_cases h : ∃j,P j y
  · obtain ⟨j,hj⟩:=h
    rw [if_pos ⟨j,hj⟩]
    simpa only [if_pos hj] using Finset.single_le_sum (fun k (_ : k∈univ)=>hn k) (mem_univ j)
  · rw [if_neg h]
    exact sum_nonneg (fun j _=>hn j)

theorem cycleGeomBound {K : ℚ} (hK : 0 ≤ K) (h1 : K < 1) (a b : ℕ) :
    ∑ i ∈ Ico a b, K^i ≤ K^a/(1-K) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  by_cases hab : a ≤ b
  · have he : (∑ i∈Ico a b, K^i)*(1-K) = K^a-K^b := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ico_succ_top hb, add_mul, ih, pow_succ]
        ring
    rw [he]
    exact sub_le_self _ (pow_nonneg hK _)
  · have he : Ico a b = ∅ := Ico_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hab))
    simpa [he] using (pow_nonneg hK a)

end ErdosSos1986.P2
