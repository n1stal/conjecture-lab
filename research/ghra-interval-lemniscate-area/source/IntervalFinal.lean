module
public import IntervalCover
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace GhRaInterval2026
open Polynomial Set MeasureTheory
open scoped ENNReal Classical

/-- The literal set of all actual Lebesgue areas of monic degree-n
polynomials with all complex roots lying on the closed interval [-2,2]. -/
def admissibleAreas (n:ℕ) : Set ℝ :=
  {s| ∃ P:Polynomial ℂ, P.Monic ∧ P.natDegree=n ∧
    (∀z:ℂ,P.IsRoot z→intervalRoot z) ∧ s=unitArea P}

/-- The actual constrained minimum (as an infimum), not a finite grid. -/
def intervalMinimum (n:ℕ) : ℝ := sInf (admissibleAreas n)

theorem admissibleAreas_bddBelow (n:ℕ) : BddBelow (admissibleAreas n) := by
  refine ⟨0,?_⟩
  intro s hs
  obtain ⟨P,_,_,_,rfl⟩:=hs
  exact ENNReal.toReal_nonneg

theorem endpoint_area_admissible (n k:ℕ) :
    unitArea (endpointPolynomial n k)∈admissibleAreas n :=
  ⟨endpointPolynomial n k,endpoint_monic n k,endpoint_degree n k,
    (fun _ hz=>endpoint_actual_roots hz),rfl⟩

theorem intervalMinimum_subsequence {m:ℕ} (hm:61≤m) :
    intervalMinimum (m^7)≤(256*Real.pi^5+1440)/(m:ℝ)^8 := by
  have h:=csInf_le (admissibleAreas_bddBelow (m^7))
    (endpoint_area_admissible (m^7) (m^5))
  exact h.trans (endpoint_sequence_area hm)

/-- Every proposed positive uniform lower bound c/n fails in arbitrarily
large degrees, by a genuine monic polynomial with roots in [-2,2].
This is the exact logical negation of the lower-bound assertion. -/
theorem interval_counterexamples_arbitrarily_large (c:ℝ) (hc:0<c) (N:ℕ) :
    ∃ n:ℕ,N≤n ∧ 0<n ∧ ∃ P:Polynomial ℂ,
      P.Monic ∧ P.natDegree=n ∧ (∀z:ℂ,P.IsRoot z→intervalRoot z) ∧
      unitArea P<c/(n:ℝ) := by
  let C:ℝ:=256*Real.pi^5+1440
  obtain ⟨m,hm⟩:=exists_nat_gt (max (61:ℝ) (max (N:ℝ) (C/c)))
  have hm61:(61:ℝ)<m:=(le_max_left _ _).trans_lt hm
  have hmN:(N:ℝ)<m:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have hmC:C/c<(m:ℝ):=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  have hm61N:61≤m:=by exact_mod_cast hm61.le
  have hm0:0<m:=by omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hm0
  have hmN' : N≤m:=by exact_mod_cast hmN.le
  have hnN:N≤m^7:=hmN'.trans (le_self_pow₀ (show 1≤m by omega) (by decide))
  have hCm:C<c*(m:ℝ):=by
    have h':C<(m:ℝ)*c:=(div_lt_iff₀ hc).mp hmC
    simpa [mul_comm] using h'
  have hsmall:C/(m:ℝ)^8<c/((m^7:ℕ):ℝ):=by
    push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have ht:=mul_lt_mul_of_pos_right hCm (pow_pos hmR 7)
    calc
      C*(m:ℝ)^7 < c*(m:ℝ)*(m:ℝ)^7:=ht
      _=c*(m:ℝ)^8:=by ring
  refine ⟨m^7,hnN,pow_pos hm0 _,endpointPolynomial (m^7) (m^5),
    endpoint_monic _ _,endpoint_degree _ _,(fun _ hz=>endpoint_actual_roots hz),?_⟩
  exact (endpoint_sequence_area hm61N).trans_lt hsmall

/-- Disproof of the precise matching lower-bound claim in Remark 4.2 of
Ghosh–Ramachandran (2026), arXiv:2604.03036v3, for I=[-2,2]. -/
theorem ghosh_ramachandran_remark42_false :
    ¬ ∃ c:ℝ,0<c ∧ ∃ N:ℕ,∀ n:ℕ,N≤n→
      c/(n:ℝ) ≤ intervalMinimum n := by
  rintro ⟨c,hc,N,hN⟩
  obtain ⟨n,hn,_,P,hP,hdeg,hroot,harea⟩:=
    interval_counterexamples_arbitrarily_large c hc N
  have hmem:unitArea P∈admissibleAreas n:=⟨P,hP,hdeg,hroot,rfl⟩
  have hmin:intervalMinimum n≤unitArea P:=
    csInf_le (admissibleAreas_bddBelow n) hmem
  exact not_lt_of_ge ((hN n hn).trans hmin) harea

#print axioms intervalMinimum_subsequence
#print axioms interval_counterexamples_arbitrarily_large
#print axioms ghosh_ramachandran_remark42_false
end GhRaInterval2026
