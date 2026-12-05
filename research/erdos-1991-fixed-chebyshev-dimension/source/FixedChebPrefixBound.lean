module
public import FixedChebMarks

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset MeasureTheory
open scoped BigOperators Classical

/-- An exact discrete antiderivative of j ↦ 2^{-floor(j/32)}. -/
def lamReserve (j : ℕ) := ((64:ℝ)-((j%32:ℕ):ℝ))*lam j

theorem lamReserve_step (j : ℕ) : lamReserve j = lam j+lamReserve (j+1) := by
  by_cases h : j%32=31
  · have hm : (j+1)%32=0 := by omega
    have hd : (j+1)/32=j/32+1 := by omega
    simp [lamReserve,lam,h,hm,hd,pow_succ] <;> ring
  · have hm : (j+1)%32=j%32+1 := by omega
    have hd : (j+1)/32=j/32 := by omega
    simp only [lamReserve,hm,hd,lam,Nat.cast_add,Nat.cast_one]
    ring

theorem lamReserve_nonneg (j : ℕ) : 0≤lamReserve j := by
  have hr : j%32<32 := Nat.mod_lt _ (by decide)
  have hc : ((j%32:ℕ):ℝ)<32 := by exact_mod_cast hr
  unfold lamReserve lam
  exact mul_nonneg (by linarith) (by positivity)

theorem lam_sum_bound (k : ℕ) : ∑ j∈Finset.range k, lam j≤64 := by
  have h : ∑ j∈Finset.range k, lam j+lamReserve k=64 := by
    induction k with
    | zero => norm_num [lamReserve,lam]
    | succ k ih => rw [Finset.sum_range_succ,add_assoc,←lamReserve_step]; exact ih
  linarith [lamReserve_nonneg k]

theorem pref_abs_of_bound {N r : ℕ} (hN:0<N) (hr:r≤N) (g : ℕ→ℝ) {C : ℝ} (hC:0≤C)
    (hg : ∀n, N≤n → n<2*N → |g n|≤C) : |pref N r g|≤C := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hr' : (r:ℝ)≤N := by exact_mod_cast hr
  unfold pref
  rw [abs_div,abs_of_pos hN',div_le_iff₀ hN']
  calc
    _ ≤ ∑ q∈range r, |g (N+q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q∈range r, C := Finset.sum_le_sum fun q hq => hg _ (by omega)
      (by have := Finset.mem_range.mp hq; omega)
    _ = (r:ℝ)*C := by simp
    _ ≤ C*N := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') hC]

theorem abs_shellPref_of_bound {N r : ℕ} (hN:0<N) (hr:r≤N) (H : ℕ→ℝ→ℝ) (t : ℝ)
    {C : ℝ} (hC:0≤C) (hH : ∀ n, N≤n → n<2*N → |H n t|≤C) :
    |shellPref N r H t|≤C := by
  apply pref_abs_of_bound hN hr _ hC
  intro n hn hn'
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    (abs_nonneg _)).trans (by simpa using hH n hn hn')

/-- All prefix endpoints are kept through interchanging the finite n and j sums. -/
theorem pref_decomp (u : Data) (k r : ℕ) (hr:r≤2^k) (t : ℝ) (E : ℕ→ℝ→ℝ)
    (H : ℕ→ℕ→ℝ→ℝ) (h :
      ∀ n, 2^k≤n → n<2*2^k →
      rowEval u n t = E n t+∑ j∈Finset.Icc 1 k, Real.cos ((n:ℝ)*t)*H j n t) :
    pref (2^k) r (fun n=>rowEval u n t) = pref (2^k) r (fun n=>E n t) +
      ∑ j∈Finset.Icc 1 k, shellPref (2^k) r (H j) t := by
  unfold shellPref pref
  have hh : (∑ q∈range r,rowEval u (2^k+q) t)=
      ∑ q∈range r,(E (2^k+q) t+∑ j∈Finset.Icc 1 k,
        Real.cos (((2^k+q:ℕ):ℝ)*t)*H j (2^k+q) t) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact h _ (by omega) (by have := Finset.mem_range.mp hq; omega)
  rw [hh,Finset.sum_add_distrib,Finset.sum_comm (s:=range r) (t:=Finset.Icc 1 k),add_div,
    Finset.sum_div]
  rw [Finset.sum_div (Finset.Icc 1 k)]

/-- Shell cancellation beyond J plus the globally bounded first J shells
gives a uniform bound independent of k or the partial endpoint r. -/
theorem pref_decomp_bound (u : Data) (k r J : ℕ) (hr:r≤2^k) (t : ℝ)
    (E : ℕ→ℝ→ℝ) (H : ℕ→ℕ→ℝ→ℝ) {C : ℝ} (hC : 0≤C)
    (hrow : ∀n,2^k≤n → n<2*2^k → rowEval u n t =
       E n t+∑ j∈Finset.Icc 1 k, Real.cos ((n:ℝ)*t)*H j n t)
    (hE : ∀n,2^k≤n → n<2*2^k → |E n t|≤C)
    (hH : ∀j∈Finset.Icc 1 k,∀n,2^k≤n → n<2*2^k → |H j n t|≤C)
    (havoid : ∀j, J≤j → j≤k → |shellPref (2^k) r (H j) t|≤lam j) :
    |pref (2^k) r (fun n=>rowEval u n t)|≤C+(J:ℝ)*C+64 := by
  rw [pref_decomp u k r hr t E H hrow]
  have h₀:=pref_abs_of_bound (N:=2^k) (by positivity) hr _ hC hE
  have hsum : ∑ j∈Finset.Icc 1 k, |shellPref (2^k) r (H j) t| ≤ (J:ℝ)*C+64 := by
    let S:=Finset.Icc 1 k
    calc
      _ ≤ ∑ j∈S, ((if j<J then C else 0)+lam j) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        by_cases h:j<J
        · rw [if_pos h]
          have hsmall:=abs_shellPref_of_bound (N:=2^k) (by positivity) hr (H j) t hC (hH j hj)
          have hlam : 0≤lam j := by unfold lam; positivity
          linarith
        · rw [if_neg h,zero_add]
          exact havoid j (by omega) (Finset.mem_Icc.mp hj).2
      _ = (∑ j∈S.filter (fun j=>j<J), C)+∑j∈S,lam j := by
        rw [Finset.sum_add_distrib,Finset.sum_filter]
      _ ≤ (∑ _j∈range J,C)+∑j∈range (k+1),lam j := by
        apply add_le_add
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro _ _ _; exact hC
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
          · intro i _ _; unfold lam; positivity
      _ ≤ _ := by simpa using (add_le_add_left (lam_sum_bound (k+1)) ((J:ℝ)*C))
  have htri := abs_add_le (pref (2^k) r (fun n=>E n t))
    (∑j∈Finset.Icc 1 k, shellPref (2^k) r (H j) t)
  have hs := Finset.abs_sum_le_sum_abs (fun j=>shellPref (2^k) r (H j) t) (Finset.Icc 1 k)
  linarith

end Erdos1991Cesaro.FixedCheb
