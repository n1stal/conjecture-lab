module
public import Upper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace DowlingExtensions
noncomputable section
def subclassCard (n:ℕ) : ℕ := Nat.card {S:Set (DSub n)//IsSubclass S}
theorem subclass_card_pos (n:ℕ) : 0<subclassCard n := by
  let : Nonempty {S:Set (DSub n)//IsSubclass S} := ⟨⟨∅, by
    constructor
    · simp
    · simp⟩⟩
  let : Finite {S:Set (DSub n)//IsSubclass S} := Finite.of_injective _ (normalClass_injective (n:=n))
  exact Nat.card_pos
theorem subclass_log_upper (ε:ℝ) (hε:0<ε) :
    ∃N:ℕ,∀n≥N, Real.log (subclassCard n : ℝ)/Real.log 2≤(1/2+ε)*n*2^(n-1) := by
  obtain ⟨N,hN⟩ := subclass_eventual_exponent ε hε
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨a,hcard,hexp⟩:=hN n hn
  have hc : (subclassCard n:ℝ)≤(2:ℝ)^a := by exact_mod_cast hcard
  have hp : (0:ℝ)<subclassCard n := by exact_mod_cast subclass_card_pos n
  have hl := Real.log_le_log hp hc
  rw [Real.log_pow] at hl
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  exact hl.trans (mul_le_mul_of_nonneg_right hexp (Real.log_nonneg (by norm_num)))
end
end DowlingExtensions
