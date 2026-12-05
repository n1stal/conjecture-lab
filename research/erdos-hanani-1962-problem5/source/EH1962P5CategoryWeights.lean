module
public import EH1962P5CategoryBalance
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Positive on every actual pair label. Using the label itself avoids
requiring a separate increasing enumeration of the sparse label set. -/
def categoryDelta (j : ℕ) : ℝ :=
  if PairLabel j then (1/4 : ℝ)*((1/2 : ℝ)^j) else 0

def categoryRadius : ℝ := ∑' j, categoryDelta j

def categorySignedDelta (η : ℕ → Bool) : ℝ := ∑' j, bitSign (η j)*categoryDelta j

theorem categoryDelta_nonneg (j : ℕ) : 0 ≤ categoryDelta j := by
  unfold categoryDelta
  split <;> positivity

theorem categoryDelta_pos {j : ℕ} (hj : PairLabel j) : 0 < categoryDelta j := by
  rw [categoryDelta,ite_eq_left hj]
  positivity

theorem categoryDelta_off (j : ℕ) (hj : ¬ PairLabel j) : categoryDelta j = 0 := by
  simp [categoryDelta,hj]

private theorem categoryDelta_le_geom (j : ℕ) :
    categoryDelta j ≤ (1/4:ℝ)*(1/2:ℝ)^j := by
  by_cases h : PairLabel j
  · simp [categoryDelta,h]
  · simp [categoryDelta,h]

theorem categoryDelta_le_one (j : ℕ) : |categoryDelta j| ≤ 1 := by
  rw [abs_of_nonneg (categoryDelta_nonneg j)]
  apply (categoryDelta_le_geom j).trans
  have h : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num) 
  linarith

theorem categoryDelta_summable : Summable categoryDelta :=
  Summable.of_nonneg_of_le categoryDelta_nonneg categoryDelta_le_geom
    (summable_geometric_two.mul_left (1/4:ℝ))

theorem categoryDelta_abs_summable : Summable (fun j => |categoryDelta j|) := by
  convert categoryDelta_summable using 1
  funext j
  exact abs_of_nonneg (categoryDelta_nonneg j)

private theorem signedDelta_summable (η : ℕ → Bool) :
    Summable (fun j => bitSign (η j)*categoryDelta j) := by
  apply Summable.of_norm_bounded categoryDelta_summable
  intro j
  rw [Real.norm_eq_abs,abs_mul,bitSign_abs,abs_of_nonneg (categoryDelta_nonneg j),one_mul]

theorem categoryRadius_pos : 0 < categoryRadius :=
  categoryDelta_summable.tsum_pos categoryDelta_nonneg (auxLabel 0)
    (categoryDelta_pos (aux_pairLabel 0))

theorem categoryRadius_le_half : categoryRadius ≤ 1/2 := by
  unfold categoryRadius
  calc
    _ ≤ ∑' j : ℕ, (1/4:ℝ)*(1/2:ℝ)^j :=
      categoryDelta_summable.tsum_le_tsum categoryDelta_le_geom
        (summable_geometric_two.mul_left (1/4:ℝ))
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)]
      norm_num

/-- Zero weighted mean forces both signs to occur among actual labels;
therefore both extreme endpoints of the signed perturbation range are excluded. -/
theorem categorySignedDelta_strict {η : ℕ → Bool}
    (hmean : Tendsto (weightedMean η) atTop (𝓝 0)) :
    -categoryRadius < categorySignedDelta η ∧ categorySignedDelta η < categoryRadius := by
  have hneg : ∃ j, PairLabel j ∧ η j=false := by
    by_contra! h
    apply category_not_constant_mean true (η:=η) _ hmean
    intro j hj
    cases he : η j
    · exact False.elim (h j hj he)
    · rfl
  have hpos : ∃ j, PairLabel j ∧ η j=true := by
    by_contra! h
    apply category_not_constant_mean false (η:=η) _ hmean
    intro j hj
    cases he : η j
    · rfl
    · exact False.elim (h j hj he)
  obtain ⟨j,hj,he⟩ := hpos
  obtain ⟨i,hi,hn⟩ := hneg
  have hlower : ∀ n, -categoryDelta n ≤ bitSign (η n)*categoryDelta n := by
    intro n
    have h := mul_le_mul_of_nonneg_right (bitSign_ge (η n)) (categoryDelta_nonneg n)
    simpa only [neg_one_mul] using h
  have hupper : ∀ n, bitSign (η n)*categoryDelta n ≤ categoryDelta n := by
    intro n
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (bitSign_le (η n)) (categoryDelta_nonneg n)
  have hlt₁ : -categoryDelta j < bitSign (η j)*categoryDelta j := by
    rw [he]
    change -categoryDelta j < 1*categoryDelta j
    linarith [categoryDelta_pos hj]
  have hlt₂ : bitSign (η i)*categoryDelta i < categoryDelta i := by
    rw [hn]
    change (-1:ℝ)*categoryDelta i < categoryDelta i
    linarith [categoryDelta_pos hi]
  have h₁ := (categoryDelta_summable.neg).tsum_lt_tsum (i:=j)
    hlower hlt₁ (signedDelta_summable η)
  have h₂ := (signedDelta_summable η).tsum_lt_tsum (i:=i)
    hupper hlt₂ categoryDelta_summable
  constructor
  · simpa [categorySignedDelta,categoryRadius,tsum_neg] using h₁
  · exact h₂

private theorem categoryTail_small {e : ℝ} (he : 0<e) :
    ∃ N : ℕ, 2*(∑' j, categoryDelta (j+N)) < e := by
  have h := tendsto_sum_nat_add categoryDelta
  have h' : Tendsto (fun N : ℕ => 2*(∑' j, categoryDelta (j+N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h'.eventually (Iio_mem_nhds he))
  exact ⟨N,hN N le_rfl⟩

private theorem categorySignedDelta_prefix (η : ℕ → Bool) (b : Bool) (N : ℕ)
    (hb : ∀ j < N, η j=b) :
    |categorySignedDelta η-bitSign b*categoryRadius| ≤ 2*(∑' j, categoryDelta (j+N)) := by
  have hs := signedDelta_summable η
  have hηtail : Summable (fun j => bitSign (η (j+N))*categoryDelta (j+N)) :=
    (summable_nat_add_iff N).mpr hs
  have hδtail : Summable (fun j => categoryDelta (j+N)) :=
    (summable_nat_add_iff N).mpr categoryDelta_summable
  have hsplitη := Summable.sum_add_tsum_nat_add N hs
  have hsplitδ := Summable.sum_add_tsum_nat_add N categoryDelta_summable
  have hpref : (∑ j ∈ Finset.range N, bitSign (η j)*categoryDelta j) =
      bitSign b*(∑ j ∈ Finset.range N, categoryDelta j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb j (Finset.mem_range.mp hj)]
  rw [hpref] at hsplitη
  have hrewrite : categorySignedDelta η-bitSign b*categoryRadius =
      (∑' j, bitSign (η (j+N))*categoryDelta (j+N)) -
        bitSign b*(∑' j,categoryDelta (j+N)) := by
    unfold categorySignedDelta categoryRadius
    rw [← hsplitη,← hsplitδ]
    ring
  have hTη : |∑' j, bitSign (η (j+N))*categoryDelta (j+N)| ≤
      ∑' j, categoryDelta (j+N) := by
    calc
      _ ≤ ∑' j, |bitSign (η (j+N))*categoryDelta (j+N)| := by
        have hnorm : Summable (fun j => ‖bitSign (η (j+N))*categoryDelta (j+N)‖) := by
          convert hδtail using 1
          funext j
          rw [Real.norm_eq_abs,abs_mul,bitSign_abs,abs_of_nonneg (categoryDelta_nonneg _),one_mul]
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
      _ = _ := by congr 1; funext j; rw [abs_mul,bitSign_abs,
        abs_of_nonneg (categoryDelta_nonneg _),one_mul]
  have hTδ : 0 ≤ ∑' j, categoryDelta (j+N) :=
    tsum_nonneg fun _ => categoryDelta_nonneg _
  rw [hrewrite]
  calc
    _ ≤ |∑' j, bitSign (η (j+N))*categoryDelta (j+N)| +
        |bitSign b*(∑' j,categoryDelta (j+N))| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
        (∑' j,bitSign (η (j+N))*categoryDelta (j+N))
        (-(bitSign b*(∑' j,categoryDelta (j+N))))
    _ ≤ _ := by rw [abs_mul,bitSign_abs,abs_of_nonneg hTδ,one_mul]; linarith

/-- For every integer offset and finite initial pattern of equal signs,
extend to a zero-mean sign sequence and a finite set of mismatch labels
with precisely that signed integer contribution. -/
private theorem category_signed_offset_prefix (m : ℤ) (b : Bool) (N : ℕ) :
    ∃ (η : ℕ→Bool) (F : Finset ℕ), (∀ j∈F,PairLabel j) ∧
      Tendsto (weightedMean η) atTop (𝓝 0) ∧
      (∀ j < N,η j=b) ∧
      (∑ j ∈ F,(j:ℝ)*bitSign (η j))=(m:ℝ) := by
  by_cases hm : m=0
  · let η : ℕ→Bool := fun j => if j < N then b else categoryAlt j
    refine ⟨η,∅,by simp,category_weighted_finite_change N ?_ categoryAlt_tendsto,?_,?_⟩
    · intro j hj
      simp [η,not_lt_of_ge hj]
    · intro j hj
      simp [η,hj]
    · simp [hm]
  let d := m.natAbs
  have hd : 0<d := by dsimp [d]; omega
  have hcof := blockLo_strictMono.tendsto_atTop
  obtain ⟨k,hk⟩ := (Filter.tendsto_atTop.mp hcof (N+d+4)).exists
  let a := blockLo k
  let c := a+d
  have haN : N ≤ a := by dsimp [a]; omega
  have hac : a<c := by dsimp [c]; omega
  have hcN : N ≤ c := haN.trans hac.le
  have hlt : c<blockHi k := by
    change a+d<a^2
    have h₁ : d+4≤a := by dsimp [a]; omega
    have h₂ : 2*a≤a^2 := by nlinarith [Nat.zero_le a,Nat.zero_le (a^2)]
    omega
  have ha : PairLabel a := main_pairLabel (k:=k) ⟨le_rfl,hac.trans hlt⟩
  have hc : PairLabel c := main_pairLabel (k:=k) ⟨hac.le,hlt⟩
  let p : Bool := decide (0 < m)
  let η : ℕ→Bool := fun j =>
    if j=a then !p else if j=c then p else if j < N then b else categoryAlt j
  have hηa : η a = !p := by simp [η]
  have hηc : η c = p := by simp [η,ne_of_gt hac]
  have hηpref : ∀ j < N,η j=b := by
    intro j hj
    have hja : j≠a := by omega
    have hjc : j≠c := by omega
    simp [η,hja,hjc,hj]
  have hηtail : ∀ j ≥ c+1,η j=categoryAlt j := by
    intro j hj
    have hja : j≠a := by omega
    have hjc : j≠c := by omega
    have hjN : ¬ j < N := by omega
    simp [η,hja,hjc,hjN]
  refine ⟨η,{a,c},?_,category_weighted_finite_change (c+1) hηtail categoryAlt_tendsto,hηpref,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with hj|hj
    · simpa [hj] using ha
    · have hjc := Finset.mem_singleton.mp hj
      simpa [hjc] using hc
  · rw [Finset.sum_insert (by simpa using ne_of_lt hac),Finset.sum_singleton,hηa,hηc]
    have hcr : (c:ℝ)=(a:ℝ)+(d:ℝ) := by exact_mod_cast (show c=a+d from rfl)
    by_cases hp : 0 < m
    · have hp' : p=true := by simp [p,hp]
      have hd' : (d:ℝ)=(m:ℝ) := by
        exact_mod_cast (show (d:ℤ)=m from Int.natAbs_of_nonneg hp.le)
      rw [hp']
      simp [bitSign]; linarith
    · have hp' : p=false := by simp [p,hp]
      have hd' : (d:ℝ)=-(m:ℝ) := by
        exact_mod_cast (show (d:ℤ)=-m from Int.ofNat_natAbs_of_nonpos (by omega))
      rw [hp']
      simp [bitSign]; linarith

/-- At each integer offset, both perturbation endpoints are approached,
though neither is attained. This is sufficient for the open-interval
category construction after adding an independent signed interval. -/
theorem category_offset_approach (m : ℤ) (b : Bool) {e : ℝ} (he : 0<e) :
    ∃ (η : ℕ→Bool) (F : Finset ℕ), (∀ j∈F,PairLabel j) ∧
      Tendsto (weightedMean η) atTop (𝓝 0) ∧
      (∑ j ∈ F,(j:ℝ)*bitSign (η j))=(m:ℝ) ∧
      |categorySignedDelta η-bitSign b*categoryRadius| < e := by
  obtain ⟨N,hN⟩ := categoryTail_small he
  obtain ⟨η,F,hF,hmean,hpref,hoff⟩ := category_signed_offset_prefix m b N
  exact ⟨η,F,hF,hmean,hoff,(categorySignedDelta_prefix η b N hpref).trans_lt hN⟩

end ErdosHanani1962
