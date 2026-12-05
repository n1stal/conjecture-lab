module
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SimonovitsSos
open Finset Filter
open scoped Topology

/-- Effective remainder in the standard Basel identity. Retains the true
pi-squared constant, with no proxy constant or numerical approximation. -/
theorem order_basel_tail {n : ℕ} (hn : 0<n) :
    (∑ d∈Icc 1 n, (1:ℝ)/(d:ℝ)^2) ≤ Real.pi^2/6 ∧
    Real.pi^2/6 ≤ (∑ d∈Icc 1 n, (1:ℝ)/(d:ℝ)^2) + 1/(n:ℝ) := by
  classical
  let f := fun d : ℕ => (1:ℝ)/(d:ℝ)^2
  let S := ∑ d∈range (n+1), f d
  have hset : range (n+1)=insert 0 (Icc 1 n) := by
    ext d
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have heq : S = ∑ d∈Icc 1 n,(1:ℝ)/(d:ℝ)^2 := by
    dsimp only [S]
    rw [hset,sum_insert (by simp)]
    simp [f]
  have hseq : Tendsto (fun m : ℕ=>∑ d∈range m,f d) atTop (𝓝 (Real.pi^2/6)) :=
    hasSum_zeta_two.tendsto_sum_nat
  have hpartial (m : ℕ) :
      (∑ d∈range (n+m+1),f d) ≤ S + 1/(n:ℝ) - 1/((n:ℝ)+m) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have ht : (0:ℝ)<(n:ℝ)+m := by positivity
      have ht' : (0:ℝ)<(n:ℝ)+m+1 := by positivity
      have hd : 1/((n:ℝ)+m) - 1/((n:ℝ)+m+1) =
          1/(((n:ℝ)+m)*((n:ℝ)+m+1)) := by field_simp; ring
      have hs : f (n+m+1) ≤ 1/((n:ℝ)+m) - 1/((n:ℝ)+m+1) := by
        rw [hd]
        dsimp [f]
        push_cast
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      rw [show n+(m+1)+1=(n+m+1)+1 by omega,sum_range_succ]
      push_cast
      rw [←add_assoc (n:ℝ) (m:ℝ) 1]
      linarith
  rw [←heq]
  constructor
  · apply ge_of_tendsto hseq
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (by intro d _ _;dsimp [f];positivity)
  · apply le_of_tendsto hseq
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    have hp:=hpartial (m-(n+1))
    have he : n+(m-(n+1))+1=m := by omega
    rw [he] at hp
    exact hp.trans (sub_le_self _ (by positivity))

end SimonovitsSos

