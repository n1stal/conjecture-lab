module

public import M2Bridge
public import SchurParams
public import PisotExtremal

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Polynomial
namespace HareSidorov

/-- Exact middle interval, parameterized by the positively isolated roots of
    the two explicit quartics. The root certificate discharges these constants. -/
theorem m2_bound_from_isolated_roots
    (a0 c0 : ℝ)
    (ha0l : 34114/100000 ≤ a0) (ha0u : a0 ≤ 34115/100000)
    (hc0l : 35843/100000 ≤ c0) (hc0u : c0 ≤ 358435/1000000)
    (hV : SchurPisot.V a0=0) (hW : SchurPisot.W c0=0)
    (q : ℝ) (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (hq2 : 2<q) (hq3 : q<3)
    (z : ℂ) (hz : Polynomial.aeval z (minpoly ℚ q)=0) :
    c0 ≤ ‖z‖ := by
  by_contra! hc
  have hzsmall : ‖z‖<1 := by linarith
  have hcc : ‖z‖<358435/1000000 := lt_of_lt_of_le hc hc0u
  obtain ⟨hcl,ha,ha',b,hb,A,B,hsch,hden,hAr,hBr,ha0,ha1,ha2,ha3,hzero⟩ :=
    m2_trace_to_ratio q h hq2 hq3 z hz hcc
  have hcp : 0<‖z‖ := by linarith
  have hR : SchurPisot.RatDisk A B := ⟨hsch,hden,hAr,hBr⟩
  have hrval : SchurPisot.rval A B (-‖z‖)=0 := by
    unfold SchurPisot.rval
    rw [hzero,zero_div]
    simp
  obtain ⟨hp,hval⟩ := SchurPisot.params_and_value A B (1/q) (b:ℝ) ‖z‖
    ha ha' hcp hzsmall hR ha0 ha1 ha2 ha3
  rw [hrval] at hval
  rcases hb with hb|hb
  · have h39 : (b:ℝ)=39 := by exact_mod_cast hb
    rw [h39] at hp hval
    exact SchurPisot.contradiction_39 (1/q) a0 ‖z‖ c0 ha ha' ha0l ha0u
      hcl hc hc0l (by linarith) hV hW hp hval
  · have h40 : (b:ℝ)=40 := by exact_mod_cast hb
    rw [h40] at hp
    have hi := SchurPisot.exclude_40 (1/q) ha ha'
    linarith [(abs_le.mp hp).2]

/-- The missing (2,3) clause of Hare--Sidorov Conjecture 1.1.
    The constant is exactly the minimum modulus of the quartic's roots. -/
theorem conj_1_1_middle :
    ∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r SchurPisot.extremalQuartic=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r SchurPisot.extremalQuartic=0 → c₂≤‖r‖) ∧
      ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 2<q → q<3 →
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 → c₂≤‖z‖ := by
  obtain ⟨a0,c0,ha0l,ha0u,hc0l,hc0u,hV,hW⟩ := SchurPisot.extremal_parameters_exist
  have hcp : 0<c0 := by linarith
  obtain ⟨hatt,hmin⟩ := SchurPisot.extremal_min_modulus hcp hW
  refine ⟨c0,hatt,hmin,?_⟩
  exact m2_bound_from_isolated_roots a0 c0 ha0l ha0u (by linarith) hc0u hV hW

end HareSidorov
#print axioms HareSidorov.conj_1_1_middle
#print axioms HareSidorov.m2_bound_from_isolated_roots
