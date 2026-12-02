module

public import OutsideBound
public import M2Assembly
public import SharpQuadratics

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Polynomial
namespace HareSidorov

/-- All three assertions of Hare--Sidorov Conjecture 1.1. The middle constant
    is specified exactly as the attained minimum modulus of the roots of the
    integer polynomial in the source. -/
theorem conj_1_1_full :
    (∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 1<q → q<2 →
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        (Real.sqrt 5-1)/2 ≤ ‖z‖) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 2<q → q<3 →
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 → c₂≤‖z‖) ∧
    (∀ m : ℕ, 3≤m → ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q →
      (m:ℝ)<q → q<(m:ℝ)+1 → ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        ((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2 ≤ ‖z‖) := by
  refine ⟨conj_1_1_outside_two_three.1, ?_,conj_1_1_outside_two_three.2⟩
  simpa only [SchurPisot.extremalQuartic] using conj_1_1_middle

/-- The original extremal examples attain the sharp constant in every interval.
    In the middle interval the minimum-modulus definition and attaining Pisot
    conjugate refer to the same constant. -/
theorem sharpness_all_intervals :
    (∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 1<q ∧ q<2 ∧
      ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=(Real.sqrt 5-1)/2) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 2<q ∧ q<3 ∧
        ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=c₂) ∧
    (∀ m : ℕ, 3≤m → ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧
      (m:ℝ)<q ∧ q<(m:ℝ)+1 ∧ ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧
        ‖z‖=((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2) := by
  refine ⟨PisotSharp.golden_tight,?_,PisotSharp.high_tight⟩
  obtain ⟨a,c,hal,hau,hcl,hcu,hV,hW⟩ := SchurPisot.extremal_parameters_exist
  obtain ⟨hatt,hmin⟩ := SchurPisot.extremal_min_modulus (by linarith : 0<c) hW
  obtain ⟨q,hql,hqu,hp,hz,hn⟩ := SchurPisot.extremal_tightness hal hau hcl hcu hV hW
  refine ⟨c,?_,?_,q,hp,hql,hqu,-(c:ℂ),hz,hn⟩
  · simpa only [SchurPisot.extremalQuartic] using hatt
  · simpa only [SchurPisot.extremalQuartic] using hmin

end HareSidorov
#print axioms HareSidorov.conj_1_1_full
#print axioms HareSidorov.sharpness_all_intervals
