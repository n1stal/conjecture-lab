module
public import CentroidScalarFinal

@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

/-- Equality in the actual scalar endpoint bound makes the input configuration
itself a global maximizer. Its interval extends on the left to exactly −b,
and its scaled polynomial is precisely Chebyshev. -/
theorem centered_interval_equality {n : ℕ} (hn : 2≤n)
    {x : Fin n→ℝ} {a b : ℝ} (hf : Feasible n x a b)
    (heq : b^n=(2:ℝ)^(n-1)) :
    ∃ L≤a, L=-b ∧ (rootPoly x).comp (C b*X)=Polynomial.Chebyshev.T ℝ (n:ℤ) := by
  have hnp : 0<n := by omega
  have hb0 := hf.b_nonneg hnp
  have hmax : ∀ y : Fin n→ℝ, ∀ A B : ℝ, Feasible n y A B → B≤b := by
    intro y A B hF
    have hB0 := hF.b_nonneg hnp
    have hBpow := centered_interval_radius hnp y A B hF.mean_zero hF.ordered hF.roots hF.bound hB0
    by_contra! hlt
    have hbad : b^n<B^n := pow_lt_pow_left₀ hlt hb0 (Nat.ne_of_gt hnp)
    rw [heq] at hbad
    exact (not_lt_of_ge hBpow) hbad
  obtain ⟨hBprod,hBpoly,hBroot⟩:=max_right_level hf hmax
  obtain ⟨L,hLA,hFL,hLprod,hLpoly,hLroot⟩:=extend_left_level hf
  have hBpos:=positive_right_of_level hnp hFL hBroot
  have hinj : Function.Injective x := by
    by_contra hni
    obtain ⟨z,B',hgt,hZ⟩:=repeated_root_improves hFL hLroot hBroot hBprod hni
    exact (not_lt_of_ge (hmax z L B' hZ)) hgt
  have hInside : ∀i,L<x i ∧ x i<b := fun i=>⟨hLroot i,hBroot i⟩
  obtain ⟨c,hc,hcin,hder,hsign,hall⟩:=critical_interlace hn x hinj L b hInside
  have hsat : ∀ i,|(rootPoly x).eval (c i)| = 1 := by
    intro i
    have hle:=hFL.eval_bound ⟨(hcin i).1.le,(hcin i).2.le⟩
    by_contra hne
    have hlt:=lt_of_le_of_ne hle hne
    obtain ⟨z,l,B',hgt,hZ⟩:=unsaturated_improves hn hFL hinj hInside hBpoly
      c hc hcin hsign hall i hlt
    exact (not_lt_of_ge (hmax z l B' hZ)) hgt
  have hLB : L<b := (hLroot ⟨0,hnp⟩).trans (hBroot ⟨0,hnp⟩)
  have hcent : (rootPoly x).coeff (n-1)=0 := by
    rw [rootPoly_coeff_pred hnp,hFL.mean_zero,neg_zero]
  obtain ⟨hL,_,hpol⟩:=saturated_real_chebyshev hn (rootPoly x)
    (rootPoly_monic x) (rootPoly_degree x) hcent L b hLB hLpoly hBpoly
    c hc hcin hder hsat hBpos
  exact ⟨L,hLA,hL,hpol⟩

end Erdos1976Centroid
