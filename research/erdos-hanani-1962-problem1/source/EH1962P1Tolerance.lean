module
public import EH1962P1Base
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- One finite candidate tolerance, for the diagonal selection in the
credited proof of Erdős–Hanani's 1962 Theorem 2. -/
def toleranceOf (k : ℕ) : ℝ := 1/((k:ℝ)+1)

def eligibleTolerance (a : ℕ → ℝ) (n k : ℕ) : Prop :=
  0 < a n → 2*a n+toleranceOf k < forwardWindow a n (toleranceOf k)

def toleranceIndex (a : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.findGreatest (eligibleTolerance a n) n

def tolerance (a : ℕ → ℝ) (n : ℕ) : ℝ := toleranceOf (toleranceIndex a n)

theorem toleranceOf_pos (k : ℕ) : 0 < toleranceOf k := by
  unfold toleranceOf
  positivity

theorem tolerance_pos (a : ℕ → ℝ) (n : ℕ) : 0 < tolerance a n :=
  toleranceOf_pos _

theorem toleranceIndex_tendsto {a : ℕ → ℝ} (hF : ForwardMass 2 a) :
    Tendsto (toleranceIndex a) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop K,hF (toleranceOf K) (toleranceOf_pos K)] with n hn hW
  have he : eligibleTolerance a n K := hW.2
  exact Nat.le_findGreatest hn he

theorem tolerance_tendsto {a : ℕ → ℝ} (hF : ForwardMass 2 a) :
    Tendsto (tolerance a) atTop (𝓝 0) := by
  have hindex := toleranceIndex_tendsto hF
  have hcast : Tendsto (fun n => (toleranceIndex a n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨K,hK⟩ := exists_nat_gt b
    filter_upwards [(tendsto_atTop.1 hindex) K] with n hn
    have hn' : (K:ℝ) ≤ (toleranceIndex a n:ℝ) := by exact_mod_cast hn
    linarith
  change Tendsto (fun n => 1/((toleranceIndex a n:ℝ)+1)) atTop (𝓝 0)
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp hcast

theorem tolerance_eventually_eligible {a : ℕ → ℝ} (hF : ForwardMass 2 a) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 
      (0 < a n → 2*a n+tolerance a n < forwardWindow a n (tolerance a n)) := by
  filter_upwards [hF (toleranceOf 0) (toleranceOf_pos 0)] with n hn
  refine ⟨hn.1,?_⟩
  have h0 : eligibleTolerance a n 0 := hn.2
  have hSel : eligibleTolerance a n (toleranceIndex a n) :=
    Nat.findGreatest_spec (Nat.zero_le n) h0
  exact hSel

end ErdosHanani1962
