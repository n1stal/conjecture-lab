module
public import EH1962P5PairBalance
public import EH1962P5PairLimits

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

private theorem same_if_not_opposite {u v : ℝ}
    (hu : u = -1 ∨ u = 1) (hv : v = -1 ∨ v = 1) (h : u≠ -v) :
    u=v := by
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · rw [hu,hv]
  · exfalso
    apply h
    norm_num [hu,hv]
  · exfalso
    apply h
    norm_num [hu,hv]
  · rw [hu,hv]

private theorem detect_pair_signs {δ ε : ℕ→ℝ} (hε : Signed ε)
    (hδ : ∀ j,|δ j|≤1) {L : ℝ}
    (hconv : Tendsto (cesaro (pairSeries δ) ε) atTop (𝓝 L)) :
    ∃ (η : ℕ→Bool) (F : Finset ℕ),
      (∀j∈F,PairLabel j) ∧ PairMatches ε η F := by
  obtain ⟨N,hN⟩ := opposite_eventually hε hδ hconv
  let η : ℕ→Bool := fun j=>if ε (j*j+1)=1 then true else false
  let F := (Finset.range N).filter (fun j=>PairLabel j ∧
    ε (j*j)≠ -ε (j*j+1))
  have hη : ∀j,PairLabel j→ε (j*j+1)=bitSign (η j) := by
    intro j hj
    rcases hε (j*j+1) (by omega) with h|h <;> norm_num [η,h,bitSign]
  refine ⟨η,F,?_,?_⟩
  · intro j hj
    exact ((Finset.mem_filter.mp hj).2).1
  · intro j hj
    refine ⟨hη j hj,?_⟩
    by_cases hf : j∈F
    · have hbad := (Finset.mem_filter.mp hf).2.2
      have hj4 := pairLabel_ge_four hj
      have hjp : 0<j*j := Nat.mul_pos (by omega) (by omega)
      rw [ite_eq_left hf,←hη j hj]
      exact same_if_not_opposite (hε _ (by omega)) (hε _ (by omega)) hbad
    · have hop : ε (j*j)= -ε (j*j+1) := by
        by_cases hlt : j<N
        · by_contra hbad
          apply hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hj,hbad⟩
        · exact hN j (by omega) hj
      rw [ite_eq_right hf,←hη j hj]
      exact hop

private def chosenSigns (η : ℕ→Bool) (F : Finset ℕ) (n : ℕ) : ℝ :=
  let j:=Nat.sqrt n
  if n=j*j then
    if j∈F then bitSign (η j) else -bitSign (η j)
  else bitSign (η j)

private theorem chosenSigns_signed (η : ℕ→Bool) (F : Finset ℕ) :
    Signed (chosenSigns η F) := by
  intro n hn
  unfold chosenSigns
  dsimp only
  by_cases h : n=Nat.sqrt n*Nat.sqrt n
  · rw [ite_eq_left h]
    by_cases hf : Nat.sqrt n∈F
    · rw [ite_eq_left hf]
      cases hb : η (Nat.sqrt n) <;> norm_num [hb,bitSign]
    · rw [ite_eq_right hf]
      cases hb : η (Nat.sqrt n) <;> norm_num [hb,bitSign]
  · rw [ite_eq_right h]
    cases hb : η (Nat.sqrt n) <;> norm_num [hb,bitSign]

private theorem chosenSigns_match (η : ℕ→Bool) (F : Finset ℕ) :
    PairMatches (chosenSigns η F) η F := by
  intro j hj
  have hj4 := pairLabel_ge_four hj
  have hs : Nat.sqrt (j*j+1)=j := Nat.sqrt_add_eq j (by omega)
  constructor
  · simp [chosenSigns,hs]
  · simp [chosenSigns,Nat.sqrt_eq]

/-- Exact characterization of the actual C₁-attainable set of the sparse
pair series, with the full sign sequence and every finite mismatch retained. -/
theorem pairSeries_attainable_iff (δ : ℕ→ℝ) (hs : Summable fun j=>|δ j|)
    (hδoff : ∀j,¬PairLabel j→δ j=0) (hδ : ∀j,|δ j|≤1) (t : ℝ) :
    t∈attainable (pairSeries δ) ↔
      ∃ (η : ℕ→Bool) (F : Finset ℕ),
        (∀j∈F,PairLabel j) ∧ Tendsto (weightedMean η) atTop (𝓝 0) ∧
          t=2*(∑ j ∈ F,(j:ℝ)*bitSign (η j))+(∑' j,bitSign (η j)*δ j) := by
  constructor
  · rintro ⟨ε,hε,hconv⟩
    obtain ⟨η,F,hF,hm⟩ := detect_pair_signs hε hδ hconv
    have hB := baselineMean_tendsto hs hδoff hF hm
    have hX := excursion_plus_weighted_tendsto hF hm
    have hlim := (hB.add hX).sub hconv
    have hfun : (fun n : ℕ => baselineMean δ ε n +
        (excursionMean ε n+weightedMean η n)-cesaro (pairSeries δ) ε n)
        = weightedMean η := by
      funext n
      rw [cesaro_pair_decomp]
      ring
    rw [hfun] at hlim
    have hw : Tendsto (weightedMean η) atTop (𝓝 (pairTarget δ η F-t)) := by
      simpa only [add_zero] using hlim
    have heq : pairTarget δ η F-t=0 :=
      tendsto_nhds_unique (hw.comp gapTime_tendsto) (weightedMean_gap_tendsto η)
    have ht : t=pairTarget δ η F := by linarith only [heq]
    refine ⟨η,F,hF,?_,ht⟩
    simpa only [heq] using hw
  · rintro ⟨η,F,hF,hw,ht⟩
    let ε := chosenSigns η F
    have hm : PairMatches ε η F := chosenSigns_match η F
    refine ⟨ε,chosenSigns_signed η F,?_⟩
    have hB := baselineMean_tendsto hs hδoff hF hm
    have hX := excursion_plus_weighted_tendsto hF hm
    have hlim := (hB.add hX).sub hw
    have hfun : (fun n : ℕ => baselineMean δ ε n +
        (excursionMean ε n+weightedMean η n)-weightedMean η n)
        = cesaro (pairSeries δ) ε := by
      funext n
      rw [cesaro_pair_decomp]
      ring
    rw [hfun] at hlim
    have ht' : t=pairTarget δ η F := ht
    simpa only [add_zero,sub_zero,←ht'] using hlim

end ErdosHanani1962
