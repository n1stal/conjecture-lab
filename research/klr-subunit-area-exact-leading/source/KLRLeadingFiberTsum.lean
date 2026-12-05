module
public import KLRLeadingPiece
public import KLRInverseAlgebra

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped BigOperators Classical ENNReal Function

/-- At a regular target, the sum over disjoint sheets is exactly the finite
sum over the actual polynomial preimages. -/
theorem leading_fiber_tsum {P : Polynomial ℂ} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree=n) (hn : 0<n) {t : ℝ}
    {B : ℕ → Set ℂ} (hdisj : Pairwise (Disjoint on B))
    (hcover : (⋃ j, B j) = {z | ‖P.eval z‖ < t ∧ P.derivative.eval z ≠ 0})
    (hinj : ∀ j, Set.InjOn P.eval (B j))
    {g : ℕ → ℂ → ℝ≥0∞}
    (hg : ∀ j z, z ∈ B j → g j (P.eval z)=inverseWeight P z)
    (hg0 : ∀ j w, w ∉ P.eval '' B j → g j w=0)
    {w : ℂ} (hw : ‖w‖<t) (hreg : RegularValue P w) :
    (∑' j, g j w) = ∑ z ∈ fiberRoots P w, inverseWeight P z := by
  classical
  let S := fiberRoots P w
  have hmem (z : ℂ) : z ∈ S ↔ P.eval z=w :=
    mem_fiberRoots hP hd hn
  have hc (z : ℂ) (hz : z∈S) : ∃ j, z ∈ B j := by
    have hz' := (hmem z).mp hz
    have hzR : z ∈ {z | ‖P.eval z‖ < t ∧ P.derivative.eval z≠0} :=
      ⟨by simpa only [hz'] using hw,hreg z hz'⟩
    rw [←hcover] at hzR
    exact mem_iUnion.mp hzR
  let f : ℂ → ℕ := fun z => if hz : z∈S then (hc z hz).choose else 0
  have hf (z : ℂ) (hz : z∈S) : z ∈ B (f z) := by
    simp only [f,dif_pos hz]
    exact (hc z hz).choose_spec
  have hf_inj : Set.InjOn f S := by
    intro z hz y hy hzy
    have hz' := (hmem z).mp hz
    have hy' := (hmem y).mp hy
    exact hinj (f z) (hf z hz) (hzy.symm ▸ hf y hy) (hz'.trans hy'.symm)
  let J := S.image f
  have hzero (j : ℕ) (hj : j∉J) : g j w=0 := by
    apply hg0
    rintro ⟨z,hzB,hzw⟩
    have hzS : z∈S := (hmem z).mpr hzw
    have hej : f z=j := by
      by_contra hne
      have hD := hdisj hne
      exact (Set.disjoint_left.mp hD) (hf z hzS) hzB
    exact hj (Finset.mem_image.mpr ⟨z,hzS,hej⟩)
  rw [tsum_eq_sum (s:=J) hzero]
  change (∑ j ∈ S.image f,g j w) = _
  rw [Finset.sum_image hf_inj]
  apply Finset.sum_congr rfl
  intro z hz
  exact ((hmem z).mp hz) ▸ hg (f z) z (hf z hz)

end KLR2025
