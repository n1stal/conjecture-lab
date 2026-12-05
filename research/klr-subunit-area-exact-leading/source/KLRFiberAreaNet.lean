module
public import KLRBase
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory Metric Set
open scoped BigOperators Classical ENNReal

private def criticalValues (P : Polynomial ℂ) : Finset ℂ :=
  P.derivative.roots.toFinset.image P.eval

private lemma all_critical_mem (P : Polynomial ℂ) (hdeg : 0 < P.natDegree)
    {z : ℂ} (hz : P.derivative.eval z=0) : P.eval z  ∈  criticalValues P := by
  apply Finset.mem_image.mpr
  refine ⟨z,?_,rfl⟩
  simp only [Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.derivative_ne_zero.mpr hdeg.ne'),
    Polynomial.IsRoot.def]
  exact hz

private lemma volume_finite_ball_union (S : Finset ℂ) (r : ℝ) :
    volume (⋃ z  ∈  S, Metric.ball z r)  ≠  ⊤ := by
  let C : Set ℂ := ⋃ z ∈ S,Metric.closedBall z r
  have hc : IsCompact C := S.isCompact_biUnion (fun z hz => isCompact_closedBall _ _)
  have hsub : (⋃ z ∈ S,Metric.ball z r) ⊆ C := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨z,hz,hwz⟩:=hw
    simp only [C,Set.mem_iUnion]
    exact ⟨z,hz,Metric.ball_subset_closedBall hwz⟩
  exact ne_of_lt ((measure_mono hsub).trans_lt hc.measure_lt_top)

private lemma area_ball_union_le (S : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (⋃ z  ∈  S, Metric.ball z r)  ≤  (S.card:ℝ)*(Real.pi*r^2) := by
  calc
    _  ≤  ∑ z  ∈  S, volume.real (Metric.ball z r) :=
      measureReal_biUnion_finset_le S _
    _ = _ := by
      simp only [Measure.real,volume_ball_real _ hr,Finset.sum_const,nsmul_eq_mul]

/-- A compact regular-value core retaining an absolute fraction of the disk area. -/
theorem compact_regular_core (P : Polynomial ℂ) (hdeg : 0 < P.natDegree)
    {s : ℝ} (hs : 0 < s) :
    ∃ K : Set ℂ, IsCompact K  ∧  K  ⊆  Metric.closedBall 0 (s/2)  ∧ 
      (∀ w ∈ K,RegularValue P w)  ∧  Real.pi*s^2/8  ≤  volume.real K := by
  classical
  let C := criticalValues P
  let δ : ℝ := s/(8*((C.card:ℝ)+1))
  have hden : 0<8*((C.card:ℝ)+1) := by positivity
  have hδ : 0<δ := div_pos hs hden
  let U : Set ℂ := ⋃ v  ∈  C, Metric.ball v δ
  let B : Set ℂ := Metric.closedBall 0 (s/2)
  let K := B \ U
  have hUo : IsOpen U := isOpen_biUnion fun v hv => isOpen_ball
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hKc : IsCompact K := hBc.diff hUo
  have hKB : K ⊆ B := Set.diff_subset
  have hreg : ∀ w ∈ K, RegularValue P w := by
    intro w hw z hz hc
    have hC : w ∈ C := by rw [←hz]; exact all_critical_mem P hdeg hc
    have hmem : w ∈ U := by
      simp only [U,Set.mem_iUnion]
      exact ⟨w,hC,Metric.mem_ball_self hδ⟩
    exact hw.2 hmem
  have hδle : δ ≤ s/8 := by
    dsimp [δ]
    apply (div_le_iff₀ hden).mpr
    have h0 : 0 ≤ (C.card:ℝ) := by positivity
    nlinarith
  have hcardδ : (C.card:ℝ)*δ ≤ s/8 := by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hmul : (C.card:ℝ)*δ^2 ≤ s^2/64 := by
    have := mul_le_mul hcardδ hδle hδ.le (by positivity : 0 ≤ s/8)
    nlinarith
  have hUarea : volume.real U ≤ Real.pi*s^2/64 := by
    have h := area_ball_union_le C hδ.le
    apply h.trans
    have hm := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
    nlinarith
  have hBfin : volume B ≠ ⊤ := ne_of_lt hBc.measure_lt_top
  have hKfin : volume K ≠ ⊤ := measure_ne_top_of_subset hKB hBfin
  have hUfin : volume U ≠ ⊤ := volume_finite_ball_union C δ
  have hBunion : B ⊆ K∪U := by
    intro z hz
    by_cases hzu:z ∈ U
    · exact Or.inr hzu
    · exact Or.inl ⟨hz,hzu⟩
  have hle : volume.real B ≤ volume.real K+volume.real U :=
    (measureReal_mono hBunion (measure_union_ne_top hKfin hUfin)).trans (measureReal_union_le K U)
  have hBeq : volume.real B=Real.pi*(s/2)^2 := by
    change (volume (Metric.closedBall (0:ℂ) (s/2))).toReal=_
    rw [Complex.volume_closedBall,←Complex.volume_ball]
    exact volume_ball_real (0:ℂ) (by positivity)
  rw [hBeq] at hle
  refine ⟨K,hKc,hKB,hreg,?_⟩
  nlinarith [Real.pi_pos]

private theorem separated_subcover (T : Finset ℂ) {r : ℝ} (hr:0<r) :
    ∃ S : Finset ℂ, S ⊆ T  ∧ 
    (∀ x ∈ S,∀ y ∈ S,x ≠ y → r ≤ dist x y)  ∧ 
    (∀ x ∈ T,∃ y ∈ S,dist x y<r) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨S,hST,hsep,hcov⟩ := ih
    by_cases hnear : ∃ y ∈ S,dist a y<r
    · refine ⟨S,hST.trans (Finset.subset_insert _ _),hsep,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hnear
      · exact hcov x hx
    · refine ⟨insert a S,?_,?_,?_⟩
      · exact Finset.insert_subset_insert _ hST
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa|hxS
        · subst x
          rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            exact False.elim (hxy rfl)
          · exact le_of_not_gt (fun h => hnear ⟨y,hyS,h⟩)
        · rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            rw [dist_comm]
            exact le_of_not_gt (fun h => hnear ⟨x,hxS,h⟩)
          · exact hsep x hxS y hyS hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa|hxT
        · subst x
          exact ⟨a,Finset.mem_insert_self _ _,by simpa using hr⟩
        · obtain ⟨y,hy,hxy⟩ := hcov x hxT
          exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

/-- A finite r-separated net of a compact value core, with a quantitative area cover. -/
theorem compact_separated_net {K : Set ℂ} (hK : IsCompact K) {r : ℝ} (hr : 0<r) :
    ∃ S : Finset ℂ, (↑S:Set ℂ) ⊆ K  ∧ 
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → r ≤ dist x y)  ∧ 
      volume.real K ≤ (S.card:ℝ)*(Real.pi*(2*r)^2) := by
  classical
  obtain ⟨T,hTK,hTf,hTcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (r/2) (by positivity)
  let T' : Finset ℂ := hTf.toFinset
  obtain ⟨S,hST,hsep,hcov⟩ := separated_subcover T' hr
  have hSK : (↑S:Set ℂ) ⊆ K := by
    intro x hx
    exact hTK (by simpa [T'] using hST hx)
  have hcover : K ⊆ ⋃ y ∈ S,Metric.ball y (2*r) := by
    intro x hx
    have hh := hTcov hx
    simp only [Set.mem_iUnion] at hh ⊢
    obtain ⟨u,hu,hxu⟩ := hh
    have hu' : u ∈ T' := by simpa [T'] using hu
    obtain ⟨y,hy,huy⟩ := hcov u hu'
    refine ⟨y,hy,?_⟩
    rw [Metric.mem_ball] at hxu ⊢
    have ht := dist_triangle x u y
    linarith
  refine ⟨S,hSK,hsep,?_⟩
  exact (measureReal_mono hcover (volume_finite_ball_union S (2*r))).trans
    (area_ball_union_le S (by positivity))

#print axioms compact_regular_core
#print axioms compact_separated_net
end KLR2025
