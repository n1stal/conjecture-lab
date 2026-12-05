module
public import EH1962Base

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Formula (37), with all positive indices and the actual natural floor. -/
def forwardWindow (a : ℕ → ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (n+1) (n+⌊η*(n:ℝ)/a n⌋₊), a k

/-- The original eventually-everywhere forward mass hypothesis.
Zero unsigned terms are ignored, as in the original corollaries for sparse series. -/
def ForwardMass (C : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    1 ≤ n ∧ (0 < a n → C*a n+η < forwardWindow a n η)

/-- Divergence of the ordinary unsigned partial sums to positive infinity. -/
def Divergent (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop

/-- A constant is sufficient if every actual nonnegative divergent sequence
having the prescribed local forward mass has every finite real C₁-limit
attainable by a full sign assignment. -/
def SufficientConstant (C : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) → Divergent a →
    ForwardMass C a → attainable a = Set.univ

/-- Also the formulation restricted to positive unsigned terms, which
does not need a convention at zero. -/
def PositiveSufficientConstant (C : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < a n) → Divergent a →
    ForwardMass C a → attainable a = Set.univ

theorem forwardMass_mono {a : ℕ → ℝ} {C C' : ℝ} (h : C ≤ C')
    (hF : ForwardMass C' a) : ForwardMass C a := by
  intro η hη
  filter_upwards [hF η hη] with n hn
  refine ⟨hn.1,fun ha => ?_⟩
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right h ha.le) le_rfl)
    (hn.2 ha)

theorem divergent_of_ge_one {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n) : Divergent a := by
  unfold Divergent
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  have hsum : (∑ k ∈ Finset.Icc 1 n,(1:ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n,a k := by
    apply Finset.sum_le_sum
    intro k hk
    exact ha k (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_const,hcard,nsmul_eq_mul,mul_one] at hsum
  exact hN.le.trans ((show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn).trans hsum)

end ErdosHanani1962
