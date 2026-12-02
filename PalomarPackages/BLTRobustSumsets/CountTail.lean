module
public import CountMoments
public import RobustLower
public import Mathlib.Data.Finset.Card
@[expose] public section

namespace RobustSumset
open scoped BigOperators
open Finset

theorem tail_bound {q d:ℕ}(hq:0<q)(y:Word q d)(s:Finset (Word q d))(a:ℝ)
    (ha:0<a)(h:∀ w∈s,a^2≤centerHits y w^2) :
    (s.card:ℝ) ≤ (q:ℝ)^d * ((d:ℝ)*(1-1/(q:ℝ))/q) / a^2 := by
  have hh:avg q d (fun w=>a^2 * indic s w) ≤ avg q d (fun w=>centerHits y w^2) := by
    apply avg_mono
    intro w
    by_cases hw:w∈s
    · simpa [indic,hw] using h w hw
    · simp only [indic,ite_eq_right hw,mul_zero]
      exact sq_nonneg _
  rw [avg_mul,indic_mean,centerHits_square hq] at hh
  have hq':0<(q:ℝ)^d := by positivity
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  rw [←mul_div_assoc] at hh
  have hh' := (div_le_iff₀ hq').mp hh
  simpa [mul_comm] using hh'

noncomputable def oneCount {d:ℕ}(w:Word 3 d):ℝ := hits (fun _=>1) w

noncomputable def highOnes (d:ℕ):Finset (Word 3 d) :=
  by classical exact univ.filter (fun w=>5*(d:ℝ)/12≤oneCount w)

noncomputable def lowSumOnes {d:ℕ}(y:Word 2 d):Finset (Word 2 d) :=
  by classical exact univ.filter (fun x=>oneCount (bitSum x y)<5*(d:ℝ)/12)

theorem highOnes_card (d:ℕ)(hd:0<d) :
    ((highOnes d).card:ℝ) ≤ (3:ℝ)^d*32/d := by
  have h := tail_bound (q:=3) (by decide) (fun _=>1) (highOnes d) ((d:ℝ)/12)
    (by positivity) (by
      intro w hw
      have hmem:5*(d:ℝ)/12≤oneCount w := (mem_filter.mp hw).2
      rw [centerHits_eq]
      change ((d:ℝ)/12)^2 ≤ (oneCount w-(d:ℝ)/3)^2
      have hd0:0<(d:ℝ) := by positivity
      have h2:(d:ℝ)/12≤oneCount w-(d:ℝ)/3 := by linarith
      exact pow_le_pow_left₀ (by positivity) h2 2)
  calc
    _ ≤ _ := h
    _ = _ := by
      have hd':(d:ℝ)≠0 := by positivity
      field_simp
      ring

theorem oneCount_bitSum {d:ℕ}(x y:Word 2 d):
    oneCount (bitSum x y)=(d:ℝ)-hits y x := by
  unfold oneCount hits
  have hd : (∑ i:Fin d,(1:ℝ))=(d:ℝ) := by simp
  rw [←hd,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hh (a b:Fin 2) :
    (if sumBit a b=(1:Fin 3) then (1:ℝ) else 0) =
      1-(if a=b then (1:ℝ) else 0) := by
    fin_cases a <;> fin_cases b <;> norm_num [sumBit]
  exact hh (x i) (y i)

theorem lowSumOnes_card (d:ℕ)(y:Word 2 d)(hd:0<d):
    ((lowSumOnes y).card:ℝ) ≤ (2:ℝ)^d*36/d := by
  have h := tail_bound (q:=2) (by decide) y (lowSumOnes y) ((d:ℝ)/12)
    (by positivity) (by
      intro w hw
      have hmem:oneCount (bitSum w y)<5*(d:ℝ)/12 := (mem_filter.mp hw).2
      rw [oneCount_bitSum] at hmem
      rw [centerHits_eq]
      have h2:(d:ℝ)/12≤hits y w-(d:ℝ)/2 := by linarith
      exact pow_le_pow_left₀ (by positivity) h2 2)
  calc
    _ ≤ _ := h
    _ = _ := by
      have hd':(d:ℝ)≠0 := by positivity
      field_simp
      ring

end RobustSumset
