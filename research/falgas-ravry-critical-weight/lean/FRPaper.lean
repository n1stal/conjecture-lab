import FRAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FalgasRavry
open Filter
open scoped Topology

noncomputable def criticalScale (l:ℕ) (m:ℝ) : ℝ :=
  m ^ (1/((l:ℝ)+1)) * (logTwo m) ^ (1-1/((l:ℝ)+1))
noncomputable def statedLeading (l:ℕ) (m c:ℝ) :=
  m*(logTwo m)^l * (1 / ((l.factorial:ℝ) * (2:ℝ)^l) + c^(l+1)/(l+1).factorial)

lemma criticalScale_pow (l:ℕ) {m:ℝ} (hm:0≤m) (hd:0≤logTwo m) :
    (criticalScale l m)^(l+1) = m*(logTwo m)^l := by
  have hz : ((l:ℝ)+1)≠0 := by positivity
  unfold criticalScale
  rw [mul_pow,←Real.rpow_mul_natCast hm,←Real.rpow_mul_natCast hd]
  push_cast
  rw [div_mul_cancel₀ 1 hz,Real.rpow_one,
      show (1-1/((l:ℝ)+1))*((l:ℝ)+1)=(l:ℝ) by field_simp;ring,
      Real.rpow_natCast]

lemma scaling_loss {A B e δ ε:ℝ} (hA:0≤A) (hB:0≤B) (hδ:0≤δ)
    (h1:δ≤1) (hε:2*δ≤ε) (he:1-δ≤e) :
    (1-ε)*(A+B) ≤ (1-δ)*(A+e*B) := by
  have h0 := mul_nonneg (sq_nonneg δ) (add_nonneg hA hB)
  have hA' := mul_nonneg hδ hA
  have he' := mul_le_mul_of_nonneg_right he hB
  have hx := mul_le_mul_of_nonneg_left
    (add_le_add (show (1-δ)*A ≤ A by linarith) he') (show 0≤1-δ by linarith)
  have hscale := mul_le_mul_of_nonneg_right (show 1-ε≤1-2*δ by linarith) (add_nonneg hA hB)
  nlinarith only [hx,hscale,h0]

/-- EJC 18 (2011), P95, Conjecture 4, p.13. Writing a multiplicative
1+o(1) factor as the sequence u→1; no upper or positive lower bound on c(m).
The eventually nonnegative scale c is automatic for positive ground sizes. -/
theorem paper_conjecture_four (l:ℕ) (hl:1≤l) (n:ℕ→ℕ) (c u:ℕ→ℝ)
    (hu:Tendsto u atTop (𝓝 1))
    (hsc:∀ᶠ m in atTop,(n m:ℝ) = c m * criticalScale l m * u m)
    (ε:ℝ) (hε:0<ε) :
    ∀ᶠ m:ℕ in atTop, ∀ F:Family (Fin (n m)), F.card=m → UnionClosed F →
      Separating F → (1-ε)*statedLeading l m (c m) ≤ (weight l F:ℝ) := by
  let δ := min (1/2:ℝ) (ε/2)
  have hd : 0<δ := lt_min (by norm_num) (by positivity)
  have hp : Tendsto (fun m => (u m)^(l+1)) atTop (𝓝 1) := by simpa using hu.pow (l+1)
  have hc : ∀ᶠ m in atTop,0≤c m := by
    filter_upwards [eventual_parameters 2,hsc,hu.eventually_const_lt (by norm_num : (0:ℝ)<1)] with m hM hN hU
    have h0 : 0<(m:ℝ) := by exact_mod_cast hM.1
    have h1 : 0<logTwo m := lt_of_lt_of_le (by norm_num) hM.2.1
    have hP : 0<criticalScale l m := by unfold criticalScale; positivity
    by_contra! hneg
    have hbad := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hP) hU
    rw [←hN] at hbad
    exact (not_lt_of_ge (Nat.cast_nonneg _)) hbad
  filter_upwards [conjecture_four_uniform l hl δ hd,eventual_parameters 0,hc,hsc,
    hp.eventually_const_lt (show 1-δ<1 by linarith)] with m hf hm hC hN hp'
  intro F hM hF hS
  let d := logTwo m
  let A : ℝ := (m:ℝ)*(d/2)^l / l.factorial
  let B : ℝ := (m:ℝ)*d^l*(c m)^(l+1)/(l+1).factorial
  have hd0 : 0≤d := hm.2.1
  have ha0 : 0≤A := by dsimp [A];positivity
  have hb0 : 0≤B := by dsimp [B];positivity
  have hpiece : statedLeading l m (c m) = A+B := by
    dsimp [statedLeading,A,B,d]
    rw [div_pow]
    ring
  have hlead : leading l (n m) m = A+(u m)^(l+1)*B := by
    unfold leading
    rw [hN,mul_pow,mul_pow,criticalScale_pow l (by positivity) hd0]
    dsimp [A,B,d]
    ring
  have h := hf (n m) F hM hF hS
  rw [hlead] at h
  rw [hpiece]
  have hδ : δ≤1 := (min_le_left _ _).trans (by norm_num : (1/2:ℝ)≤1)
  have hδε : 2*δ≤ε := by have := min_le_right (1/2:ℝ) (ε/2); dsimp [δ]; linarith
  exact (scaling_loss ha0 hb0 hd.le hδ hδε hp'.le).trans h

/-- EJC Conjecture 2. The displayed premise is n/√(m log₂m)→c, equivalent
to the paper's additive little-o premise when c>0. -/
theorem paper_conjecture_two (n:ℕ→ℕ) (c:ℝ) (hc:0<c)
    (h:Tendsto (fun m:ℕ => (n m:ℝ)/Real.sqrt ((m:ℝ)*logTwo m)) atTop (𝓝 c))
    (ε:ℝ) (hε:0<ε) :
    ∀ᶠ m:ℕ in atTop, ∀ F:Family (Fin (n m)), F.card=m → UnionClosed F →
      Separating F → ((1+c^2)/2-ε)*((m:ℝ)*logTwo m) ≤ (total F:ℝ) := by
  let u := fun m:ℕ => ((n m:ℝ)/Real.sqrt ((m:ℝ)*logTwo m))/c
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [u,div_self hc.ne'] using h.div_const c
  have hsc : ∀ᶠ m:ℕ in atTop,(n m:ℝ)=c*criticalScale 1 m*u m := by
    filter_upwards [eventual_parameters 2] with m hm
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm.1
    have hd : 0<logTwo m := lt_of_lt_of_le (by norm_num) hm.2.1
    have hs : criticalScale 1 m=Real.sqrt ((m:ℝ)*logTwo m) := by
      dsimp [criticalScale]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hm'.le hd.le]
      norm_num
    rw [hs]
    have hroot : Real.sqrt ((m:ℝ)*logTwo m) ≠0 := (Real.sqrt_pos.2 (mul_pos hm' hd)).ne'
    dsimp [u]
    field_simp
  let C := (1+c^2)/2
  have hC : 0<C := by dsimp [C];positivity
  filter_upwards [paper_conjecture_four 1 (by omega) n (fun _ => c) u hu hsc (ε/C) (div_pos hε hC)] with m hh
  intro F hf hu hs
  have z := hh F hf hu hs
  have f0 : total F=weight 1 F := by simp [total,weight]
  have hLead : statedLeading 1 m c = ((m:ℝ)*logTwo m)*C := by
    change (m:ℝ)*(logTwo m)^1*(1/((1:ℝ)*2^1)+c^2/2) = (m*logTwo m)*((1+c^2)/2)
    ring
  rw [hLead] at z
  rw [f0]
  convert z using 1
  dsimp [C] at *
  field_simp

#print axioms paper_conjecture_two
#print axioms paper_conjecture_four
end FalgasRavry
