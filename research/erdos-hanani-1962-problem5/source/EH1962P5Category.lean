module
public import EH1962P5CategoryWeights
public import EH1962P5CategoryPadding
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- The fixed actual sequence for the category clause of Problem 5. -/
def categorySeries (n : ℕ) : ℝ :=
  pairSeries categoryDelta n + categoryPad (1-categoryRadius) n

theorem categorySeries_nonneg (n : ℕ) : 0≤categorySeries n := by
  unfold categorySeries
  apply add_nonneg _ (categoryPad_nonneg (by linarith [categoryRadius_le_half]) n)
  unfold pairSeries
  dsimp
  split
  · split
    · positivity
    · split
      · exact add_nonneg (Nat.cast_nonneg _) (categoryDelta_nonneg _)
      · exact le_rfl
  · exact le_rfl

private theorem categoryRadius_lt_half : categoryRadius<1/2 := by
  have h0 : ¬ PairLabel 0 := fun h => by have := pairLabel_ge_four h; omega
  have hle : ∀ j : ℕ, categoryDelta j ≤ (1/4:ℝ)*(1/2:ℝ)^j := by
    intro j
    by_cases hj : PairLabel j
    · simp [categoryDelta,hj]
    · simp [categoryDelta,hj]
  have hlt : categoryDelta 0 < (1/4:ℝ)*(1/2:ℝ)^0 := by
    rw [categoryDelta_off 0 h0]
    norm_num
  have h := categoryDelta_summable.tsum_lt_tsum (i:=0) hle hlt
    (summable_geometric_two.mul_left (1/4:ℝ))
  change categoryRadius < _ at h
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at h
  norm_num at h
  exact h

private theorem integral_offset (η : ℕ→Bool) (F : Finset ℕ) :
    ∃ m : ℤ, (∑ j ∈ F,(j:ℝ)*bitSign (η j))=(m:ℝ) := by
  refine ⟨∑ j ∈ F,(j:ℤ)*(if η j then 1 else -1),?_⟩
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  cases η j <;> simp [bitSign]

/-- Exact attainable set as the disjoint union of the open intervals
of radius one centered at the even integers. -/
theorem categorySeries_attainable_iff (t : ℝ) :
    t∈attainable categorySeries ↔ ∃ m : ℤ, |t-2*(m:ℝ)|<1 := by
  have hC : 0<1-categoryRadius := by linarith [categoryRadius_le_half]
  unfold categorySeries
  rw [pairSeries_padded_iff categoryDelta hC]
  constructor
  · rintro ⟨l,r,hl,hr,ht⟩
    obtain ⟨η,F,hF,hmean,hel⟩ :=
      (pairSeries_attainable_iff categoryDelta categoryDelta_abs_summable categoryDelta_off
        categoryDelta_le_one l).mp hl
    obtain ⟨m,hm⟩ := integral_offset η F
    obtain ⟨hlo,hhi⟩ := categorySignedDelta_strict hmean
    change l=2*(∑ j ∈ F,(j:ℝ)*bitSign (η j))+categorySignedDelta η at hel
    rw [hm] at hel
    have hh := abs_le.mp hr
    refine ⟨m,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith
  · rintro ⟨m,hm⟩
    let y := t-2*(m:ℝ)
    have hy : |y|<1 := hm
    let b : Bool := decide (0≤y)
    have hR := categoryRadius_pos
    have hR' := categoryRadius_lt_half
    have hd : |y-bitSign b*categoryRadius|<1-categoryRadius := by
      have hy' := abs_lt.mp hy
      by_cases h : 0≤y
      · have hb : b=true := by simp [b,h]
        rw [hb]
        change |y-1*categoryRadius|<1-categoryRadius
        apply abs_lt.mpr
        constructor <;> linarith
      · have hb : b=false := by simp [b,h]
        rw [hb]
        change |y-(-1:ℝ)*categoryRadius|<1-categoryRadius
        apply abs_lt.mpr
        constructor <;> linarith
    let e := 1-categoryRadius-|y-bitSign b*categoryRadius|
    have he : 0<e := sub_pos.mpr hd
    obtain ⟨η,F,hF,hmean,hoff,hclose⟩ := category_offset_approach m b he
    let l := 2*(m:ℝ)+categorySignedDelta η
    let r := y-categorySignedDelta η
    have hl : l∈attainable (pairSeries categoryDelta) := by
      apply (pairSeries_attainable_iff categoryDelta categoryDelta_abs_summable categoryDelta_off
        categoryDelta_le_one l).mpr
      refine ⟨η,F,hF,hmean,?_⟩
      change 2*(m:ℝ)+categorySignedDelta η=
        2*(∑ j ∈ F,(j:ℝ)*bitSign (η j))+categorySignedDelta η
      rw [hoff]
    have hr : |r|≤1-categoryRadius := by
      dsimp [r]
      have htriangle : |y-categorySignedDelta η|≤
          |y-bitSign b*categoryRadius|+|categorySignedDelta η-bitSign b*categoryRadius| := by
        calc
          _ = |(y-bitSign b*categoryRadius)+(-(categorySignedDelta η-bitSign b*categoryRadius))| := by congr 1;ring
          _ ≤ _ := by
            simpa only [abs_neg] using (abs_add_le
              (y-bitSign b*categoryRadius) (-(categorySignedDelta η-bitSign b*categoryRadius)))
      dsimp [e] at hclose
      linarith
    exact ⟨l,r,hl,hr,by dsimp [l,r,y];ring⟩

private theorem odd_iff_no_even_near (t : ℝ) :
    (∀ m : ℤ, t≠2*(m:ℝ)+1) ↔ ∃ m : ℤ, |t-2*(m:ℝ)|<1 := by
  constructor
  · intro h
    let m : ℤ := ⌊(t+1)/2⌋
    have hl : (m:ℝ)≤(t+1)/2 := Int.floor_le _
    have hu : (t+1)/2<(m:ℝ)+1 := Int.lt_floor_add_one _
    have hneq : t≠2*(m:ℝ)-1 := by
      intro he
      apply h (m-1)
      push_cast
      linarith
    refine ⟨m,abs_lt.mpr ⟨?_,?_⟩⟩
    · have hle : 2*(m:ℝ)-1≤t := by linarith
      exact (by linarith [lt_of_le_of_ne hle (Ne.symm hneq)])
    · linarith
  · rintro ⟨m,hm⟩ k hk
    have h := abs_lt.mp hm
    rw [hk] at h
    have h1 : (k:ℝ)<(m:ℝ) := by linarith
    have h2 : (m:ℝ)<(k:ℝ)+1 := by linarith
    have hi1 : k<m := by exact_mod_cast h1
    have hi2 : m<k+1 := by exact_mod_cast h2
    omega

theorem categorySeries_attainable_exact :
    attainable categorySeries = {x : ℝ | ∀ m : ℤ, x≠2*(m:ℝ)+1} := by
  ext x
  exact (categorySeries_attainable_iff x).trans (odd_iff_no_even_near x).symm

theorem categorySeries_attainable_open : IsOpen (attainable categorySeries) := by
  have hset : attainable categorySeries =
      ⋃ m : ℤ, Set.Ioo (2*(m:ℝ)-1) (2*(m:ℝ)+1) := by
    ext x
    rw [categorySeries_attainable_iff]
    simp only [Set.mem_iUnion,Set.mem_Ioo]
    constructor
    · rintro ⟨m,hm⟩
      have h := abs_lt.mp hm
      exact ⟨m,by linarith,by linarith⟩
    · rintro ⟨m,hl,hu⟩
      exact ⟨m,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  rw [hset]
  exact isOpen_iUnion fun _=>isOpen_Ioo

theorem categorySeries_attainable_dense : Dense (attainable categorySeries) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_cases ha : x∈attainable categorySeries
  · exact ⟨x,hx,ha⟩
  · rw [categorySeries_attainable_exact] at ha
    change ¬ (∀ m : ℤ, x≠2*(m:ℝ)+1) at ha
    push Not at ha
    obtain ⟨m,hm⟩ := ha
    obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp ho x hx
    let d := min (e/2) (1/2)
    let y := x-d
    have hd : 0<d := lt_min (by positivity) (by norm_num)
    have hde : d<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hd1 : d≤1/2 := min_le_right _ _
    have hyU : y∈U := by
      apply hball
      change dist y x<e
      rw [Real.dist_eq]
      dsimp [y]
      rw [show x-d-x= -d by ring,abs_neg,abs_of_pos hd]
      exact hde
    have hyA : y∈attainable categorySeries := by
      rw [categorySeries_attainable_iff]
      refine ⟨m,?_⟩
      dsimp [y]
      rw [hm]
      apply abs_lt.mpr
      constructor <;> linarith
    exact ⟨y,hyU,hyA⟩

/-- Strong exact set example for the original category question. -/
theorem exists_attainable_open_dense_not_all_interval :
    ∃ a : ℕ→ℝ, (∀ n,0≤a n) ∧
      attainable a = {x : ℝ | ∀ m : ℤ, x≠2*(m:ℝ)+1} ∧
      IsOpen (attainable a) ∧ Dense (attainable a) ∧
      (1:ℝ)∉attainable a := by
  refine ⟨categorySeries,categorySeries_nonneg,categorySeries_attainable_exact,
    categorySeries_attainable_open,categorySeries_attainable_dense,?_⟩
  rw [categorySeries_attainable_exact]
  intro h
  exact h 0 (by norm_num)

/-- Literally: second category in every point of (0,2), without
containing that very interval. This negates the 1962 Problem 5
category implication, with the actual C₁-attainable set. -/
theorem erdos_hanani_1962_problem5_category_negative :
    ∃ a : ℕ→ℝ, (∀ n,0≤a n) ∧
      (∀ x∈Set.Ioo (0:ℝ) 2, ∀ U : Set ℝ,
        IsOpen U → x∈U → ¬ IsMeagre (U∩attainable a)) ∧
      ¬ Set.Ioo (0:ℝ) 2 ⊆ attainable a := by
  obtain ⟨a,ha,heq,ho,hd,h1⟩ := exists_attainable_open_dense_not_all_interval
  refine ⟨a,ha,?_,?_⟩
  · intro x hx U hU hxU
    exact not_isMeagre_of_isOpen (hU.inter ho)
      ((dense_iff_inter_open.mp hd) U hU ⟨x,hxU⟩)
  · intro h
    exact h1 (h (by norm_num))

#print axioms exists_attainable_open_dense_not_all_interval
#print axioms erdos_hanani_1962_problem5_category_negative

end ErdosHanani1962
