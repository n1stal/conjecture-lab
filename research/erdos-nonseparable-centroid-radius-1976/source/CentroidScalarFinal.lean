module
public import CentroidCompact
public import CentroidRepeated
public import CentroidPerturb
public import CentroidSaturated
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

theorem centered_interval_radius {n : ℕ} (hn:0<n) (x:Fin n→ℝ) (a b:ℝ)
    (hmean:∑i,x i=0) (hab:a≤b) (hroots:∀i,x i∈Set.Icc a b)
    (hbound:∀t∈Set.Icc a b,∏i,|t-x i|≤1) (hb0:0≤b) :
    b^n≤(2:ℝ)^(n-1) := by
  have h : Feasible n x a b := ⟨hmean,hab,hroots,hbound⟩
  by_cases h1 : n=1
  · subst n
    have hh:= hmean
    have hx : x 0=0 := by simpa [Fin.sum_univ_one] using hh
    have hB := hbound b ⟨hab,le_rfl⟩
    simpa [Fin.prod_univ_one,hx,abs_of_nonneg hb0] using hB
  have hn2 : 2≤n := by omega
  obtain ⟨y,A,B,hF,hmax⟩ := exists_max_config hn
  obtain ⟨hBprod,hBpoly,hBroot⟩ := max_right_level hF hmax
  obtain ⟨L,hLA,hFL,hLprod,hLpoly,hLroot⟩ := extend_left_level hF
  have hBpos := positive_right_of_level hn hFL hBroot
  have hinj : Function.Injective y := by
    by_contra hni
    obtain ⟨z,B',hgt,hZ⟩ := repeated_root_improves hFL hLroot hBroot hBprod hni
    exact (not_lt_of_ge (hmax z L B' hZ)) hgt
  have hInside : ∀i,L<y i∧y i<B := fun i => ⟨hLroot i,hBroot i⟩
  obtain ⟨c,hc,hcin,hder,hsign,hall⟩ := critical_interlace hn2 y hinj L B hInside
  have hsat : ∀i,|(rootPoly y).eval (c i)|=1 := by
    intro i
    have hle:=hFL.eval_bound ⟨(hcin i).1.le,(hcin i).2.le⟩
    by_contra hne
    have hlt:=lt_of_le_of_ne hle hne
    obtain ⟨z,l,B',hgt,hZ⟩:=unsaturated_improves hn2 hFL hinj hInside hBpoly
      c hc hcin hsign hall i hlt
    exact (not_lt_of_ge (hmax z l B' hZ)) hgt
  have hLB : L<B := (hLroot ⟨0,hn⟩).trans (hBroot ⟨0,hn⟩)
  have hcent : (rootPoly y).coeff (n-1)=0 := by
    rw [rootPoly_coeff_pred hn,hFL.mean_zero,neg_zero]
  obtain ⟨_,hpow⟩ := saturated_real_radius hn2 (rootPoly y)
    (rootPoly_monic y) (rootPoly_degree y) hcent L B hLB hLpoly hBpoly
    c hc hcin hder hsat hBpos
  exact (pow_le_pow_left₀ hb0 (hmax x a b h) _).trans hpow.le

end Erdos1976Centroid
