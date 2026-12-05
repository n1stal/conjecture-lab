module
public import EH1962P5RowsArithmetic

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

def labelWeight (η : ℕ → Bool) (j : ℕ) : ℝ :=
  if PairLabel j then (j:ℝ)*bitSign (η j) else 0

/-- As-yet unbalanced main pairs. Their contributions are positive; all
balanced, spare and incomplete pairs have only a vanishing normalized error. -/
def MainBad (η : ℕ → Bool) (h : ℕ) : Prop :=
  (∃ k, MainAt k (2*h)) ∧ η (2*h+1)=true

def badWeight (η : ℕ → Bool) (h : ℕ) : ℝ :=
  if MainBad η h then 4*(h:ℝ)+1 else 0

def badMass (η : ℕ → Bool) (M : ℕ) : ℝ :=
  ∑ h ∈ Finset.range M, badWeight η h

theorem badWeight_nonneg (η : ℕ → Bool) (h : ℕ) : 0 ≤ badWeight η h := by
  unfold badWeight
  split <;> positivity

theorem badMass_nonneg (η : ℕ → Bool) (M : ℕ) : 0 ≤ badMass η M :=
  Finset.sum_nonneg fun h _ => badWeight_nonneg η h

theorem labelWeight_abs_le (η : ℕ → Bool) (j : ℕ) :
    |labelWeight η j| ≤ (j:ℝ) := by
  unfold labelWeight
  split
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j),bitSign_abs,mul_one]
  · simp

theorem pairWeight_close {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) (h : ℕ) :
    |labelWeight η (2*h) + labelWeight η (2*h+1) - badWeight η h|
 ≤ 1 + auxWeight (2*h) := by
  by_cases hm : ∃ k, MainAt k (2*h)
  · obtain ⟨k,hk⟩ := hm
    have h1 : PairLabel (2*h) := main_pairLabel hk
    have h2 : PairLabel (2*h+1) := main_pairLabel ((main_pair_iff k h).mp hk)
    have he := (hr k h hk).1
    have hEven : labelWeight η (2*h) = 2*(h:ℝ) := by
      simp [labelWeight,h1,he,bitSign]
    have haux := auxWeight_nonneg (2*h)
    cases ho : η (2*h+1) with
    | false =>
      have hb : ¬ MainBad η h := by simp [MainBad, ho]
      have hOdd : labelWeight η (2*h+1) = -(2*(h:ℝ)+1) := by
        simp [labelWeight,h2,ho,bitSign]
      have hbz : badWeight η h=0 := ite_eq_right hb
      rw [hEven,hOdd,hbz,show (2:ℝ)*(h:ℝ)+(-(2*(h:ℝ)+1))-0 = -1 by ring,abs_neg,abs_one]
      linarith
    | true =>
      have hb : MainBad η h := ⟨⟨k,hk⟩,ho⟩
      have hOdd : labelWeight η (2*h+1) = 2*(h:ℝ)+1 := by
        simp [labelWeight,h2,ho,bitSign]
      have hbz : badWeight η h=4*(h:ℝ)+1 := ite_eq_left hb
      rw [hEven,hOdd,hbz,show (2:ℝ)*(h:ℝ)+(2*(h:ℝ)+1)-(4*(h:ℝ)+1)=0 by ring,abs_zero]
      linarith
  · have hn1 : ¬MainBad η h := fun hb => hm hb.1
    have hn2 : ¬PairLabel (2*h+1) := by
      rintro ⟨k,hk | hk⟩
      · exact hm ⟨k,(main_pair_iff k h).mpr hk⟩
      · exact aux_not_odd h k hk
    have haux : |labelWeight η (2*h)| ≤ auxWeight (2*h) := by
      by_cases hl : PairLabel (2*h)
      · obtain ⟨k,hk | hk⟩ := hl
        · exact False.elim (hm ⟨k,hk⟩)
        · have ha : auxWeight (2*h)=((2*h:ℕ):ℝ) := ite_eq_left ⟨k,hk⟩
          rw [ha]
          exact labelWeight_abs_le _ _
      · rw [labelWeight,ite_eq_right hl,abs_zero]
        exact auxWeight_nonneg _
    have hz : labelWeight η (2*h+1)=0 := ite_eq_right hn2
    have hbz : badWeight η h=0 := ite_eq_right hn1
    rw [hz,hbz,add_zero,sub_zero]
    linarith

theorem sumWeight_pair_close {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) (M : ℕ) :
    |(∑ j ∈ Finset.range (2*M), labelWeight η j) - badMass η M| ≤ 5*(M:ℝ) := by
  rw [sum_range_pair,badMass,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ h ∈ Finset.range M,
        |labelWeight η (2*h)+labelWeight η (2*h+1)-badWeight η h| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.range M, (1+auxWeight (2*h)) :=
          Finset.sum_le_sum (fun h _ => pairWeight_close hr h)
    _ = (M:ℝ)+∑ h ∈ Finset.range M, auxWeight (2*h) := by
          rw [Finset.sum_add_distrib]
          simp
    _ ≤ _ := by linarith [auxWeight_even_budget M]

theorem sumWeight_prefix_close {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) (N : ℕ) :
    |(∑ j ∈ Finset.range N, labelWeight η j) - badMass η (N/2)| ≤ 6*(N:ℝ) := by
  let M := N/2
  have hM : N/2=M := rfl
  have hMN : M ≤ N := Nat.div_le_self _ _
  have hMr : (M:ℝ) ≤ N := by exact_mod_cast hMN
  have hp := sumWeight_pair_close hr M
  rw [hM]
  by_cases he : N=2*M
  · have hh : |(∑ j ∈ Finset.range N, labelWeight η j)-badMass η M| ≤ 5*(M:ℝ) := by
      simpa only [he] using hp
    linarith
  · have ho : N=2*M+1 := by
      change N ≠ 2*(N/2) at he
      dsimp [M]
      omega
    have hs : (∑ j ∈ Finset.range N, labelWeight η j) =
        (∑ j ∈ Finset.range (2*M), labelWeight η j)+labelWeight η (2*M) := by
      rw [ho,Finset.sum_range_succ]
    rw [hs,show (∑ j ∈ Finset.range (2*M),labelWeight η j)+labelWeight η (2*M)-badMass η M =
      ((∑ j ∈ Finset.range (2*M),labelWeight η j)-badMass η M)+labelWeight η (2*M) by ring]
    refine (abs_add_le _ _).trans ?_
    have htail := labelWeight_abs_le η (2*M)
    have htailN : ((2*M:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*M ≤ N by omega)
    linarith

theorem weightedMean_close {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) (n : ℕ) :
    |weightedMean η n - badMass η ((Nat.sqrt n+1)/2)/(n:ℝ)| ≤ 
      6*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ) := by
  rw [weightedMean,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [Finset.sum_filter]
  change |(∑ j ∈ Finset.range (Nat.sqrt n+1),labelWeight η j)-
      badMass η ((Nat.sqrt n+1)/2)| ≤ _
  exact sumWeight_prefix_close hr _

/-- If every bad pair is either in the first B indices or divisible by d,
its weight is bounded by a finite initial mass plus a sparse arithmetic progression. -/
theorem badMass_upper (η : ℕ → Bool) (B d M : ℕ) (hd : 0 < d)
    (hbad : ∀ h < M, MainBad η h → h < B ∨ d ∣ h) :
    badMass η M ≤ (4*(B:ℝ)+1)*(B:ℝ) + (4*(M:ℝ)+1)*((M/d:ℕ)+1) := by
  let w : ℕ → ℝ := fun h => 4*(h:ℝ)+1
  have hw : ∀ h, 0 ≤ w h := fun h => by dsimp [w]; positivity
  have hp : badMass η M ≤ 
      (∑ h ∈ (Finset.range M).filter (fun h=>h < B), w h)+
      ∑ h ∈ (Finset.range M).filter (fun h=>d ∣ h), w h := by
    unfold badMass
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    have hM := Finset.mem_range.mp hh
    unfold badWeight
    by_cases hb : MainBad η h
    · rw [ite_eq_left hb]
      rcases hbad h hM hb with hB | hD
      · rw [ite_eq_left hB]
        dsimp [w]
        split <;> linarith [hw h]
      · rw [ite_eq_left hD]
        dsimp [w]
        split <;> linarith [hw h]
    · rw [ite_eq_right hb]
      split <;> split <;> positivity
  have hB : (∑ h ∈ (Finset.range M).filter (fun h=>h < B), w h) ≤ (4*(B:ℝ)+1)*(B:ℝ) := by
    calc
      _ ≤ ∑ h ∈ Finset.range B, w h :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro h hh
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hh).2) (by intros; exact hw _)
      _ ≤ ∑ _h ∈ Finset.range B, (4*(B:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro h hh
        have hle : (h:ℝ) ≤ B := by exact_mod_cast (Finset.mem_range.mp hh).le
        dsimp [w]
        linarith
      _ = _ := by simp; ring
  have hD : (∑ h ∈ (Finset.range M).filter (fun h=>d ∣ h),w h) ≤ 
      (4*(M:ℝ)+1)*((M/d:ℕ)+1) := by
    let S := (Finset.range M).filter (fun h=>d ∣ h)
    change (∑ h ∈ S,w h) ≤ _
    calc
      _ ≤ ∑ _h ∈ S,(4*(M:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro h hh
        have hle : (h:ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hh).1).le
        dsimp [w]
        linarith
      _ = (4*(M:ℝ)+1)*(S.card:ℝ) := by simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast card_dvd_range d M hd
  linarith

/-- At the end of a large complete block, a single unhit row contributes a
uniform positive fraction after normalizing by the squared block endpoint. -/
theorem badMass_lower_missing {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) {r k : ℕ} (hrk : r < k) (hm : ∀ m, y r m ≠ true) :
    (blockHi k:ℝ)^2 / (4*(2^(r+1):ℕ)) ≤ badMass η (blockHi k/2) := by
  let U := blockHi k
  let d : ℕ := 2^(r+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdhalf : 2^r < d := by
    dsimp [d]
    rw [pow_succ]
    have hh : 0 < (2:ℕ)^r := by positivity
    omega
  have hdiv : (4*d) ∣ U := by
    have he : (4*d)=(2:ℕ)^(r+3) := by
      dsimp [d]
      rw [show r+3=(r+1)+2 by omega,pow_add]
      norm_num ; ring
    rw [he]
    exact blockHi_dvd_two_pow (by omega)
  obtain ⟨v,hv⟩ := hdiv
  have hUeq : U=4*(d*v) := by simpa [mul_assoc] using hv
  let f : ℕ → ℕ := fun t => 2^r + d*(v+t)
  have hbounds : ∀ t < v, d*v ≤ f t ∧ f t < 2*(d*v) := by
    intro t ht
    constructor
    · dsimp [f]
      rw [Nat.mul_add]
      exact (Nat.le_add_right (d*v) (d*t)).trans (Nat.le_add_left (d*v+d*t) (2^r))
    · have ht' : t+1 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left d ht'
      calc
        f t < d + d*(v+t) := Nat.add_lt_add_right hdhalf _
        _ = d*v+d*(t+1) := by ring
        _ ≤ d*v+d*v := add_le_add le_rfl hmul
        _ = 2*(d*v) := by ring
  have hmain : ∀ t < v, MainAt k (2*f t) := by
    intro t ht
    have hb := hbounds t ht
    have hlo : 2*blockLo k ≤ U := blockLo_twice_le_hi k
    change blockLo k ≤ 2*f t ∧ 2*f t < U
    omega
  have hslot : ∀ t, rowSlot r (f t) := fun t => rowSlot_progression r (v+t)
  have hB : ∀ t < v, MainBad η (f t) := by
    intro t ht
    refine ⟨⟨k,hmain t ht⟩,?_⟩
    cases ho : η (2*f t+1) with
    | true => rfl
    | false =>
      obtain ⟨s,hs,hsSlot,m',hm',hval⟩ := (hr k (f t) (hmain t ht)).2.mp ho
      have he := rowSlot_unique (hslot t) hsSlot
      exact False.elim (hm m' (by simpa [← he] using hval))
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    have he : d*(v+a)=d*(v+b) := by omega
    have he' := Nat.eq_of_mul_eq_mul_left hd he
    omega
  let S := (Finset.range v).image f
  have hsub : S ⊆ Finset.range (U/2) := by
    intro h hh
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
    have hb := hbounds t (Finset.mem_range.mp ht)
    exact Finset.mem_range.mpr (by omega)
  have hweight : ∀ h∈S, (U:ℝ) ≤ badWeight η h := by
    intro h hh
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
    have ht' := Finset.mem_range.mp ht
    rw [badWeight,ite_eq_left (hB t ht')]
    have hnat : U ≤ 4*f t+1 := by have hb := hbounds t ht'; omega
    exact_mod_cast hnat
  have hcard : S.card=v := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj,Finset.card_range]
  have hsum : (U:ℝ)*(v:ℝ) ≤ badMass η (U/2) := by
    calc
      _ = ∑ _h ∈ S, (U:ℝ) := by simp [hcard] ; ring
      _ ≤ ∑ h ∈ S, badWeight η h := Finset.sum_le_sum hweight
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intros; exact badWeight_nonneg _ _)
  have hUr : (U:ℝ) = 4*(d:ℝ)*(v:ℝ) := by
    exact_mod_cast (show U=4*d*v by simpa [mul_assoc] using hv)
  have hquot : (U:ℝ)^2/(4*(d:ℝ))=(U:ℝ)*(v:ℝ) := by
    apply (div_eq_iff (by positivity : 4*(d:ℝ) ≠ 0)).2
    calc
      (U:ℝ)^2 = (U:ℝ)*(U:ℝ) := by ring
      _ = (U:ℝ)*(4*(d:ℝ)*(v:ℝ)) := congrArg ((U:ℝ)*·) hUr
      _ = _ := by ring
  change (U:ℝ)^2/(4*(d:ℝ)) ≤ badMass η (U/2)
  rw [hquot]
  exact hsum

end ErdosHanani1962
