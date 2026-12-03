import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
open Real Set
namespace FranklRecovery.Mask
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-- The entropy curvature is at least four bits-per-nat in squared-probability units.
We only differentiate on (0,1); continuity supplies both endpoints. -/
theorem strong_concave : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => binEntropy x + 2*x^2) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x => log (1-x) - log x + 4*x)
    (f'' := fun x => 4 - 1/(x*(1-x)))
  · fun_prop
  · intro x hx
    simp only [interior_Icc, mem_Ioo] at hx
    have B := hasDerivAt_binEntropy hx.1.ne' hx.2.ne
    have A : HasDerivAt (fun z:ℝ=>2*z^2) (4*x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (2:ℝ)) using 1 <;> simp <;> ring
    exact (B.add A).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, mem_Ioo] at hx
    have nx:x≠0:=hx.1.ne'
    have ny:1-x≠0:=(sub_pos.mpr hx.2).ne'
    have a := ((hasDerivAt_id x).const_sub (1:ℝ)).log ny
    have b := Real.hasDerivAt_log nx
    have c := (hasDerivAt_id x).const_mul (4:ℝ)
    apply HasDerivAt.hasDerivWithinAt
    convert (a.sub b).add c using 1 <;> first | rfl | (simp only [id_eq]; field_simp; ring)
  · intro x hx
    simp only [interior_Icc, mem_Ioo] at hx
    have hpos:0<x*(1-x):=mul_pos hx.1 (sub_pos.mpr hx.2)
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hpos).mpr
    nlinarith [sq_nonneg (2*x-1)]

/-- Mutual information between a Bernoulli mask and its observed Boolean output, in nats. -/
theorem bit_gap {t p q:ℝ} (ht:t∈Icc (0:ℝ) 1) (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1) :
    2*t*(1-t)*(p-q)^2 ≤ binEntropy (t*p+(1-t)*q) - t*binEntropy p-(1-t)*binEntropy q := by
  have H := strong_concave.2 hp hq ht.1 (sub_nonneg.mpr ht.2) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul] at H
  nlinarith only [H]

/-- The tangent used by the .385 mask protocol; valid at endpoints of [0,1]. -/
theorem bit_anchor {t p q:ℝ} (ht:t∈Icc (0:ℝ) 1) (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1)
    (b:ℝ) : 2*t*b*((1-t)*(p-q))-t*(1-t)*b^2 ≤
      (binEntropy (t*p+(1-t)*q)-t*binEntropy p-(1-t)*binEntropy q)/2 := by
  have H:=bit_gap ht hp hq
  have K:=mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg ((p-q)-b))
  nlinarith only [H,K]
#print axioms bit_anchor
end FranklRecovery.Mask

