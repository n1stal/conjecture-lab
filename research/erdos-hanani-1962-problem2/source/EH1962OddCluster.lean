module
public import EH1962Cesaro

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Between two partial-sum indices with unit terms, the signed partial
sum changes by at most the number of intervening unit terms. -/
private theorem unit_partial_bound {a ε : ℕ → ℝ} (hs : Signed ε)
    {u v : ℕ} (huv : u ≤ v)
    (hunit : ∀ k : ℕ, u < k → k ≤ v → a k = 1) :
    |partialSum a ε v - partialSum a ε u| ≤ ((v-u : ℕ) : ℝ) := by
  rw [partial_sub (a := a) (ε := ε) huv]
  calc
    |∑ k ∈ Finset.Ioc u v, ε k * a k| ≤
        ∑ k ∈ Finset.Ioc u v, |ε k * a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc u v, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hku,hkv⟩ := Finset.mem_Ioc.mp hk
      rcases hs k (by omega) with he | he <;> simp [hunit k hku hkv,he]
    _ = ((v-u : ℕ) : ℝ) := by
      rw [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]

/-- An odd triple of equal positive unsigned terms has a net signed
jump of magnitude at least one of the terms. -/
private theorem odd_cluster_jump {a ε : ℕ → ℝ} {B : ℝ} {N : ℕ}
    (hs : Signed ε) (hN : 1 ≤ N) (hB : 0 < B)
    (ha0 : a N = B) (ha1 : a (N+1) = B) (ha2 : a (N+2) = B) :
    B ≤ |partialSum a ε (N+2)-partialSum a ε (N-1)| := by
  have hstep (i : ℕ) :
      partialSum a ε (i+1) - partialSum a ε i = ε (i+1)*a (i+1) := by
    rw [partial_sub (a := a) (ε := ε) (u := i) (v := i+1) (by omega)]
    have hsingleton : Finset.Ioc i (i+1) = {i+1} := by
      ext k
      simp only [Finset.mem_Ioc,Finset.mem_singleton]
      omega
    rw [hsingleton,Finset.sum_singleton]
  have h0 := hstep (N-1)
  rw [show N-1+1=N by omega,ha0] at h0
  have h1 := hstep N
  rw [ha1] at h1
  have h2 := hstep (N+1)
  rw [show N+1+1=N+2 by omega,ha2] at h2
  have hjump : partialSum a ε (N+2)-partialSum a ε (N-1) =
      B*(ε N + ε (N+1) + ε (N+2)) := by
    calc
      partialSum a ε (N+2)-partialSum a ε (N-1) =
          (partialSum a ε N-partialSum a ε (N-1)) +
          (partialSum a ε (N+1)-partialSum a ε N) +
          (partialSum a ε (N+2)-partialSum a ε (N+1)) := by ring
      _ = B*(ε N + ε (N+1) + ε (N+2)) := by rw [h0,h1,h2]; ring
  have habs : (1 : ℝ) ≤ |ε N + ε (N+1) + ε (N+2)| := by
    rcases hs N hN with h₀ | h₀ <;>
      rcases hs (N+1) (by omega) with h₁ | h₁ <;>
      rcases hs (N+2) (by omega) with h₂ | h₂ <;>
      rw [h₀,h₁,h₂] <;> norm_num
  rw [hjump,abs_mul,abs_of_pos hB]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hB.le

/-- A finite row whose values remain within B/4 of a value deviating
from L by at least B/2 has a same-sign deviation sum. -/
private theorem large_interval_sum {s : ℕ → ℝ} {I : Finset ℕ}
    {B L b : ℝ} (hB : 0 < B) (hcard : (I.card : ℝ) = B/4)
    (hb : B/2 ≤ |b-L|) (hclose : ∀ k ∈ I, |s k-b| ≤ B/4) :
    B^2/16 ≤ |∑ k ∈ I, (s k-L)| := by
  by_cases hpos : 0 ≤ b-L
  · have hb' : B/2 ≤ b-L := by simpa only [abs_of_nonneg hpos] using hb
    have hpoint : ∀ k ∈ I, B/4 ≤ s k-L := by
      intro k hk
      have hl := (abs_le.mp (hclose k hk)).1
      linarith
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_const,nsmul_eq_mul,hcard] at hsum
    have habs := le_abs_self (∑ k ∈ I, (s k-L))
    nlinarith
  · have hneg : b-L ≤ 0 := le_of_lt (lt_of_not_ge hpos)
    have hb' : B/2 ≤ -(b-L) := by simpa only [abs_of_nonpos hneg] using hb
    have hpoint : ∀ k ∈ I, s k-L ≤ -(B/4) := by
      intro k hk
      have hu := (abs_le.mp (hclose k hk)).2
      linarith
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_const,nsmul_eq_mul,hcard] at hsum
    have hsnonpos : ∑ k ∈ I, (s k-L) ≤ 0 := by nlinarith [sq_nonneg B]
    rw [abs_of_nonpos hsnonpos]
    nlinarith

/-- Local quantitative obstruction: between sufficiently long runs of
unit terms, the three equal positive terms force one of the two exact
adjacent intervals to have a quadratic signed-partial-sum deviation. -/
theorem odd_cluster_large_interval {a ε : ℕ → ℝ} {L B : ℝ} {N m : ℕ}
    (hs : Signed ε) (hNm : m+1 ≤ N) (hm : 0 < m) (hB : 0 < B)
    (hmB : (m : ℝ) = B/4)
    (ha0 : a N = B) (ha1 : a (N+1) = B) (ha2 : a (N+2) = B)
    (hbefore : ∀ k, N-m < k → k < N → a k = 1)
    (hafter : ∀ k, N+2 < k → k ≤ N+m+1 → a k = 1) :
    ∃ u v : ℕ, ((u=N-m ∧ v=N-1) ∨ (u=N+2 ∧ v=N+m+1)) ∧
      |∑ k ∈ Finset.Icc u v, (partialSum a ε k-L)| ≥ B^2/16 := by
  have hjump := odd_cluster_jump hs (by omega : 1 ≤ N) hB ha0 ha1 ha2
  have htriangle : |partialSum a ε (N+2)-partialSum a ε (N-1)| ≤
      |partialSum a ε (N+2)-L| + |partialSum a ε (N-1)-L| := by
    calc
      |partialSum a ε (N+2)-partialSum a ε (N-1)| =
          |(partialSum a ε (N+2)-L) + -(partialSum a ε (N-1)-L)| := by
        congr 1
        ring
      _ ≤ |partialSum a ε (N+2)-L| + |-(partialSum a ε (N-1)-L)| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hend : B/2 ≤ |partialSum a ε (N-1)-L| ∨
      B/2 ≤ |partialSum a ε (N+2)-L| := by
    by_cases h : B/2 ≤ |partialSum a ε (N-1)-L|
    · exact Or.inl h
    · right
      have hlt := lt_of_not_ge h
      linarith
  rcases hend with hb | ha
  · refine ⟨N-m,N-1,Or.inl ⟨rfl,rfl⟩,?_⟩
    refine large_interval_sum hB ?_ hb ?_
    · have hc : (Finset.Icc (N-m) (N-1)).card = m := by
        rw [Nat.card_Icc]
        omega
      rw [hc,hmB]
    · intro k hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
      have hl := unit_partial_bound hs hhi
        (fun i hi hle => hbefore i (by omega) (by omega))
      have hnat : N-1-k ≤ m := by omega
      have hreal : ((N-1-k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      calc
        |partialSum a ε k-partialSum a ε (N-1)| =
            |partialSum a ε (N-1)-partialSum a ε k| := abs_sub_comm _ _
        _ ≤ ((N-1-k : ℕ) : ℝ) := hl
        _ ≤ (m : ℝ) := hreal
        _ = B/4 := hmB
  · refine ⟨N+2,N+m+1,Or.inr ⟨rfl,rfl⟩,?_⟩
    refine large_interval_sum hB ?_ ha ?_
    · have hc : (Finset.Icc (N+2) (N+m+1)).card = m := by
        rw [Nat.card_Icc]
        omega
      rw [hc,hmB]
    · intro k hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
      have hl := unit_partial_bound hs hlo
        (fun i hi hle => hafter i hi (by omega))
      have hnat : k-(N+2) ≤ m := by omega
      have hreal : ((k-(N+2) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      calc
        |partialSum a ε k-partialSum a ε (N+2)| ≤ ((k-(N+2) : ℕ) : ℝ) := hl
        _ ≤ (m : ℝ) := hreal
        _ = B/4 := hmB

end ErdosHanani1962
