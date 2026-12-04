module
public import FPITaylor

@[expose] public section
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

theorem abs_of_error {a b e B:ℝ} (h:|a-b|≤e) (hb:|b|≤B) :
    |a|≤e+B := by
  calc
    |a|=|(a-b)+b|:=by ring_nf
    _ ≤ |a-b| +|b|:=abs_add_le _ _
    _ ≤ _:=add_le_add h hb

/-- Telescoping error of a product, with separate magnitude and error bounds. -/
theorem mul_diff_bound (a a' b b' A B ea eb:ℝ)
    (ha:|a'|≤A) (hb:|b|≤B) (he:|a-a'|≤ea) (hf:|b-b'|≤eb) :
    |a*b-a'*b'|≤ea*B+A*eb := by
  rw [show a*b-a'*b'=(a-a')*b+a'*(b-b') by ring]
  have hA:0≤A:=(abs_nonneg _).trans ha
  have he0:0≤ea:=(abs_nonneg _).trans he
  calc
    _ ≤ |(a-a')*b| +|a'*(b-b')|:=abs_add_le _ _
    _ = |a-a'| *|b| +|a'| *|b-b'|:=by rw [abs_mul,abs_mul]
    _ ≤ ea*B+A*eb:=add_le_add
      (mul_le_mul he hb (abs_nonneg _) he0)
      (mul_le_mul ha hf (abs_nonneg _) hA)

structure TrigInt where
  sn:ℤ
  cs:ℤ
  deriving DecidableEq

def trigApprox (p:ℤ) : TrigInt := ⟨taylorInt 1 p,taylorInt 0 p⟩

theorem trig_approx_error (p:ℤ) (hp:|val p|≤8) :
    |val (trigApprox p).sn-Real.sin (val p)|≤(10^13:ℝ)/(Q:ℝ) ∧
    |val (trigApprox p).cs-Real.cos (val p)|≤(10^13:ℝ)/(Q:ℝ) := by
  constructor
  · simpa [trigApprox,trigReal] using taylorHorner_large 1 (by decide) p hp
  · simpa [trigApprox,trigReal] using taylorHorner_large 0 (by decide) p hp

#print axioms trig_approx_error
end
end A38FPI
