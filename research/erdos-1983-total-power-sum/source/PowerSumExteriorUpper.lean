module
public import PowerSumBase
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite

@[expose] public section
noncomputable section
set_option maxHeartbeats 350000

namespace Erdos1983PowerSum
open Finset
open scoped BigOperators Classical

theorem exterior_primitive_norm {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : ‖ζ‖ = 1 := by
  have hpow : ‖ζ‖^n = (1:ℝ)^n := by
    rw [← norm_pow,hζ.pow_eq_one,norm_one,one_pow]
  rcases lt_trichotomy ‖ζ‖ (1:ℝ) with h | h | h
  · have hh := pow_lt_pow_left₀ h (norm_nonneg ζ) hn.ne'
    exact (not_lt_of_ge hpow.ge hh).elim
  · exact h
  · have hh := pow_lt_pow_left₀ h (show (0:ℝ)≤1 by norm_num) hn.ne'
    exact (not_lt_of_ge hpow.le hh).elim

theorem exterior_unity_power_sum {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (k : ℕ) (hk : 0<k) (hkn : k≤n) :
    powerSum (fun i : Fin n => ζ^i.val) k = if k=n then (n:ℂ) else 0 := by
  unfold powerSum
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (ζ^i)^k)]
  have he : (∑ i ∈ range n, (ζ^i)^k) = ∑ i ∈ range n, (ζ^k)^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he]
  by_cases h : k=n
  · subst k
    simp [hζ.pow_eq_one]
  · rw [if_neg h]
    have hne : ζ^k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk.ne' (lt_of_le_of_ne hkn h)
    have hpow : (ζ^k)^n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul,hζ.pow_eq_one,one_pow]
    have hh := geom_sum_mul (ζ^k) n
    rw [hpow,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

theorem exterior_unity_total {n : ℕ} (hn : 0<n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    powerTotal (fun i : Fin n => ζ^i.val) = n := by
  unfold powerTotal
  rw [Finset.sum_eq_single (n-1)]
  · have he : n-1+1=n := by omega
    rw [he, exterior_unity_power_sum hζ n hn le_rfl,if_pos rfl]
    simp
  · intro k hk hne
    have hkn : k+1≤n := by
      have := Finset.mem_range.mp hk
      omega
    rw [exterior_unity_power_sum hζ (k+1) (by omega) hkn,
      if_neg (show k+1≠n by omega),norm_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Perturb every root other than the designated root 1 strictly outwards. -/
def exteriorUnityPerturb {n : ℕ} (ζ : ℂ) (r : ℝ) (i : Fin n) : ℂ :=
  if i.val=0 then 1 else (r:ℂ)*ζ^i.val

theorem exterior_perturb_one {n : ℕ} (ζ : ℂ) :
    exteriorUnityPerturb (n:=n) ζ 1 = fun i : Fin n => ζ^i.val := by
  funext i
  unfold exteriorUnityPerturb
  split_ifs with h
  · simp [h]
  · simp

theorem exterior_perturb_strict {n : ℕ} (hn : 0<n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {r : ℝ} (hr : 1<r) :
    Outside (exteriorUnityPerturb (n:=n) ζ r) := by
  let i₀ : Fin n := ⟨0,hn⟩
  refine ⟨i₀,by simp [exteriorUnityPerturb,i₀],?_⟩
  intro j hj
  have hj0 : j.val≠0 := by
    intro h
    apply hj
    apply Fin.ext
    exact h
  rw [exteriorUnityPerturb,if_neg hj0,norm_mul,norm_pow,
    exterior_primitive_norm hn hζ,one_pow,mul_one]
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<r by linarith)] using hr

theorem exterior_perturb_continuous {n : ℕ} (ζ : ℂ) :
    Continuous (fun r : ℝ => powerTotal (exteriorUnityPerturb (n:=n) ζ r)) := by
  unfold powerTotal
  apply continuous_finsetSum
  intro k hk
  apply Continuous.norm
  unfold powerSum
  apply continuous_finsetSum
  intro i hi
  apply Continuous.pow
  unfold exteriorUnityPerturb
  split_ifs
  · exact continuous_const
  · exact Complex.continuous_ofReal.mul continuous_const

/-- Matching linear upper order on the literal strict exterior domain, via
actual tuples approaching the roots of unity. -/
theorem exterior_total_upper_approx {n : ℕ} (hn : 0<n) (ε : ℝ) (hε : 0<ε) :
    ∃ z : Fin n → ℂ, Outside z ∧ powerTotal z < n+ε := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hc : ContinuousAt (fun r:ℝ => powerTotal (exteriorUnityPerturb (n:=n) ζ r)) 1 :=
    (exterior_perturb_continuous (n:=n) ζ).continuousAt
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  let r : ℝ := 1+δ/2
  have hr : 1<r := by dsimp [r]; linarith
  have hd : dist r (1:ℝ)<δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]
    dsimp [r]
    linarith
  refine ⟨exteriorUnityPerturb ζ r,exterior_perturb_strict hn hζ hr,?_⟩
  have hf := hh hd
  change dist (powerTotal (exteriorUnityPerturb ζ r))
    (powerTotal (exteriorUnityPerturb ζ 1)) < ε at hf
  rw [exterior_perturb_one, exterior_unity_total hn hζ, Real.dist_eq] at hf
  linarith [le_abs_self (powerTotal (exteriorUnityPerturb (n:=n) ζ r)-(n:ℝ))]

#print axioms exterior_total_upper_approx
end Erdos1983PowerSum
