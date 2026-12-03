import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import EntropyGramWF
open scoped BigOperators
open Finset
set_option maxHeartbeats 3500000
namespace FranklMaxCert
noncomputable section
/-- n genuinely odd Taylor terms. The same definition over rational and real inputs. -/
def oddLogSum {K : Type*} [Field K] (n : ℕ) (t : K) : K :=
  ∑ i ∈ range n, 2 * t^(2*i+1)/(2*(i:K)+1)

def oddLogErr {K : Type*} [Field K] (n : ℕ) (t : K) : K :=
  2*t^(2*n+1)/((2*(n:K)+1)*(1-t^2))

/-- The complete geometric tail begins with a pointwise majorant for the first omitted odd term. -/
theorem log_odd_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    oddLogSum n t ≤ Real.log (1+t)-Real.log (1-t) ∧
    Real.log (1+t)-Real.log (1-t) ≤ oddLogSum n t + oddLogErr n t := by
  let a : ℕ → ℝ := fun k => 2 * t^(2*k+1)/(2*(k:ℝ)+1)
  have hsum : HasSum a (Real.log (1+t)-Real.log (1-t)) := by
    convert Real.hasSum_log_sub_log_of_abs_lt_one (x:=t) (by rwa [abs_of_nonneg ht]) using 1
    funext k
    dsimp [a]
    ring
  have htail := (hasSum_nat_add_iff' (f:=a) n).2 hsum
  have h2 : t^2 < 1 := by nlinarith [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  have hden : 0 < 2*(n:ℝ)+1 := by positivity
  let c := 2*t^(2*n+1)/(2*(n:ℝ)+1)
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg t) h2).mul_left c
  have hmaj (k : ℕ) : a (k+n) ≤ c*(t^2)^k := by
    dsimp [a,c]
    rw [show 2*(k+n)+1=2*n+1+2*k by omega, pow_add, pow_mul]
    push_cast
    have hpos : 0≤2*t^(2*n+1)*(t^2)^k := by positivity
    have hbase : (2*t^(2*n+1)*(t^2)^k)/(2*((k:ℝ)+n)+1) ≤
        (2*t^(2*n+1)*(t^2)^k)/(2*(n:ℝ)+1) := by
      apply div_le_div_of_nonneg_left hpos hden
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
    convert hbase using 1 <;> ring
  have hlo := htail.nonneg (fun k => by dsimp [a]; positivity)
  have hhi := hasSum_le hmaj htail hgeo
  change 0 ≤ (Real.log (1+t) - Real.log (1-t)) - oddLogSum n t at hlo
  change (Real.log (1+t) - Real.log (1-t)) - oddLogSum n t ≤ c*(1-t^2)⁻¹ at hhi
  have herr : c*(1-t^2)⁻¹=oddLogErr n t := by
    dsimp [c,oddLogErr]
    rw [div_mul_eq_div_div,div_eq_mul_inv (2 * t ^ (2 * n + 1) / (2 * ↑n + 1))]
  rw [herr] at hhi
  constructor <;> linarith

/-- A rational input, two rational enclosures. Only rational inequalities remain to reflect. -/
theorem log_q_enclosure {q t lo hi : ℚ} (n : ℕ) (ht : 0≤t) (ht' : t<1)
    (hq : q*(1-t)=1+t) (hlo : lo≤oddLogSum n t)
    (hhi : oddLogSum n t + oddLogErr n t≤hi) :
    (lo:ℝ) ≤ Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ (hi:ℝ) := by
  have htr : 0≤(t:ℝ) := by exact_mod_cast ht
  have htr' : (t:ℝ)<1 := by exact_mod_cast ht'
  have hqr : (q:ℝ)*(1-t)=1+t := by exact_mod_cast hq
  have he : (q:ℝ)=(1+t)/(1-t) := (eq_div_iff (by linarith)).2 hqr
  have hl : Real.log (q:ℝ) = Real.log (1+(t:ℝ))-Real.log (1-(t:ℝ)) := by
    rw [he,Real.log_div (by linarith) (by linarith)]
  apply And.intro
  · rw [hl]
    apply le_trans _ (log_odd_bounds n htr htr').1
    simpa [oddLogSum] using (show ((lo:ℚ):ℝ)≤((oddLogSum n t:ℚ):ℝ) by exact_mod_cast hlo)
  · rw [hl]
    apply le_trans (log_odd_bounds n htr htr').2
    simpa [oddLogSum,oddLogErr] using (show (((oddLogSum n t+oddLogErr n t):ℚ):ℝ)≤(hi:ℝ) by exact_mod_cast hhi)

#print axioms log_odd_bounds
#print axioms log_q_enclosure
end
end FranklMaxCert
