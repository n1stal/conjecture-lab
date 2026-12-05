/- Exact FormalConjectures szabo_strong interface as a consequence of the
   stronger eventual exact value theorem. The O(N) result itself was
   already proved/certified in September 2026 by JenW1N; no novelty claim.
   Interface wrapper; no old problem stub imported. -/
module
public import EventualKernel

@[expose] public section
namespace Erdos272Eventual
open Filter Asymptotics

theorem szabo_strong_from_eventual_exact :
    (fun N ↦ (Erdos272.maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventual_exact_value,eventually_ge_atTop (1:ℕ)] with n h hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hfloor : (((n-1)/4:ℕ):ℝ)≤(n:ℝ) := by
    exact_mod_cast ((Nat.div_le_self (n-1) 4).trans (Nat.sub_le _ _))
  have hnon : (0:ℝ)≤(((n-1)/4:ℕ):ℝ) := by positivity
  change ‖(Erdos272.maxArithInterCard n:ℝ)-(n:ℝ)^2/2‖≤2*‖(n:ℝ)‖
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  rw [h]
  unfold targetSize
  push_cast only [Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_choose_two]
  exact abs_le.mpr ⟨by nlinarith only [hnR,hnon],by nlinarith only [hnR,hfloor]⟩

#print axioms szabo_strong_from_eventual_exact
end Erdos272Eventual
