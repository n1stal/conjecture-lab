module

public import SchurInitialCoeffs
public import TraceM2

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Polynomial
namespace HareSidorov

/-- A conjugate violating the candidate sharp interval forces the normalized
    reciprocal ratio into one of two explicit Schur prefixes. -/
theorem m2_trace_to_ratio (q : ℝ) (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (hq2 : 2<q) (hq3 : q<3)
    (z : ℂ) (hz : Polynomial.aeval z (minpoly ℚ q)=0)
    (hc : ‖z‖<358435/1000000) :
    1/3≤‖z‖ ∧ 1/3≤1/q ∧ 1/q≤10/29 ∧
    ∃ b : ℤ, (b=39 ∨ b=40) ∧ ∃ A B : ℂ[X],
      SchurPisot.DiskSchur (fun w => A.eval w/B.eval w) ∧
      (∀ w : ℂ, ‖w‖<1 → B.eval w≠0) ∧
      (∀ n, star (A.coeff n)=A.coeff n) ∧
      (∀ n, star (B.coeff n)=B.coeff n) ∧
      A.coeff 0=((1/q:ℝ):ℂ)*B.coeff 0 ∧
      A.coeff 1=((1/q:ℝ):ℂ)*B.coeff 1+(SchurPisot.g1 (1/q):ℂ)*B.coeff 0 ∧
      A.coeff 2=((1/q:ℝ):ℂ)*B.coeff 2+(SchurPisot.g1 (1/q):ℂ)*B.coeff 1+
        (SchurPisot.g2 (1/q):ℂ)*B.coeff 0 ∧
      A.coeff 3=((1/q:ℝ):ℂ)*B.coeff 3+(SchurPisot.g1 (1/q):ℂ)*B.coeff 2+
        (SchurPisot.g2 (1/q):ℂ)*B.coeff 1+(SchurPisot.g3 (1/q) (b:ℝ):ℂ)*B.coeff 0 ∧
      A.eval ((-‖z‖:ℝ):ℂ)=0 := by
  have hzsmall : ‖z‖<1 := by linarith
  have hzq : z≠(q:ℂ) := by
    intro he
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<q)] at hzsmall
    linarith
  have hz0 : z≠0 := by
    intro he
    subst z
    have hint : IsIntegral ℚ q := h.2.1.tower_top
    have hne := minpoly.coeff_zero_ne_zero hint (by linarith : q≠0)
    apply hne
    simpa [Polynomial.aeval_def,Polynomial.eval₂_at_zero] using hz
  have hcp : 0<‖z‖ := norm_pos_iff.mpr hz0
  have hWin : (27899/10000:ℝ) ≤ 1/‖z‖ := by
    apply (le_div_iff₀ hcp).mpr
    linarith
  obtain ⟨hql,hcl,hzneg,hunit,hn0,hm0,hn1,hn2,b,hb,hn3⟩ :=
    PisotM2Trace.reduce_m2 h hq3 z hz hzsmall hWin
  have hqp : 0<q := by linarith
  have ha : (1/3:ℝ)≤1/q := by apply (le_div_iff₀ hqp).mpr; linarith
  have ha' : 1/q≤(10/29:ℝ) := by apply (div_le_iff₀ hqp).mpr; linarith
  obtain ⟨A,B,hsch,hden,hAr,hBr,ha0,ha1,ha2,ha3,hzero⟩ :=
    SchurPisot.pisot_ratio_coeffs h z hz hzq b hunit hn0 hm0 hn1 hn2 hn3
  exact ⟨hcl,ha,ha',b,hb,A,B,hsch,hden,hAr,hBr,ha0,ha1,ha2,ha3,hzneg ▸ hzero⟩

end HareSidorov
#print axioms HareSidorov.m2_trace_to_ratio
