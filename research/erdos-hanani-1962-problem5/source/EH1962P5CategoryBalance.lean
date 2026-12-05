module
public import EH1962P5Schedule

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- The default alternating signs on all labels. -/
def categoryAlt (j : ℕ) : Bool := decide (j % 2 = 0)

private def mainLabel (j : ℕ) : Prop := ∃ k, MainAt k j
private def auxOnly (j : ℕ) : Prop := ∃ k, j = auxLabel k

private theorem mainLabel_pair (h : ℕ) : mainLabel (2*h) ↔ mainLabel (2*h+1) := by
  constructor <;> rintro ⟨k,hk⟩
  · exact ⟨k,(main_pair_iff k h).mp hk⟩
  · exact ⟨k,(main_pair_iff k h).mpr hk⟩

private theorem main_aux_disjoint {j : ℕ} (hm : mainLabel j) : ¬ auxOnly j := by
  rintro ⟨i,rfl⟩
  obtain ⟨k,hk⟩ := hm
  exact aux_not_main i k hk

private def altMain (j : ℕ) : ℝ :=
  if mainLabel j then (j : ℝ) * bitSign (categoryAlt j) else 0

private theorem altMain_pair (h : ℕ) :
    |altMain (2*h) + altMain (2*h+1)| ≤ 1 := by
  have he : (2*h)%2=0 := by omega
  by_cases hm : mainLabel (2*h)
  · have hm' := (mainLabel_pair h).mp hm
    have hs : altMain (2*h)+altMain (2*h+1) = -1 := by
      simp [altMain,hm,hm',categoryAlt,he,bitSign]
    rw [hs]
    norm_num
  · have hm' : ¬ mainLabel (2*h+1) := fun h' => hm ((mainLabel_pair h).mpr h')
    simp [altMain,hm,hm']

private theorem altMain_abs (j : ℕ) : |altMain j| ≤ (j : ℝ) := by
  by_cases h : mainLabel j
  · rw [altMain,ite_eq_left h,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),bitSign_abs,mul_one]
  · simp [altMain,h]

private theorem altMain_even_prefix (h : ℕ) :
    |∑ j ∈ Finset.range (2*h), altMain j| ≤ (h:ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have hh := altMain_pair h
    calc
      _ = |(∑ j ∈ Finset.range (2*h), altMain j) + (altMain (2*h)+altMain (2*h+1))| := by
        congr 1
        ring
      _ ≤ |∑ j ∈ Finset.range (2*h), altMain j| + |altMain (2*h)+altMain (2*h+1)| :=
        abs_add_le _ _
      _ ≤ (h:ℝ)+1 := add_le_add ih hh
      _ = (↑(h+1):ℝ) := by push_cast; ring

private theorem altMain_prefix (H : ℕ) :
    |∑ j ∈ Finset.range (H+1), altMain j| ≤ 2*((H:ℝ)+1) := by
  let h := (H+1)/2
  have he : H+1=2*h ∨ H+1=2*h+1 := by dsimp [h]; omega
  have hh : h ≤ H+1 := by dsimp [h]; omega
  have hhr : (h:ℝ) ≤ (H:ℝ)+1 := by exact_mod_cast hh
  rcases he with he | he
  · rw [he]
    exact (altMain_even_prefix h).trans (by linarith)
  · have hf : 2*h=H := by omega
    rw [he,Finset.sum_range_succ]
    calc
      _ ≤ |∑ j ∈ Finset.range (2*h), altMain j| + |altMain (2*h)| := abs_add_le _ _
      _ ≤ (h:ℝ)+(↑(2*h):ℝ) := add_le_add (altMain_even_prefix h) (altMain_abs _)
      _ ≤ 2*((H:ℝ)+1) := by rw [hf]; linarith

private theorem aux_doubling (k : ℕ) : 2*auxLabel k ≤ auxLabel (k+1) := by
  unfold auxLabel
  rw [blockHi_succ]
  have hk := blockHi_ge_four k
  have h2 : 2*blockHi k ≤ blockHi k ^ 2 := by
    nlinarith [Nat.zero_le (blockHi k),Nat.zero_le ((blockHi k)^2)]
  calc
    _ ≤ blockHi k ^2 := h2
    _ ≤ (blockHi k^2)*(blockHi k^2) := Nat.le_mul_self _
    _ = _ := by ring

private theorem aux_prefix_bound (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (auxLabel i : ℝ)) ≤ 2*(auxLabel k : ℝ) := by
  induction k with
  | zero =>
    have h : 0 ≤ (auxLabel 0:ℝ) := Nat.cast_nonneg _
    simp
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := aux_doubling k
    have hr : (2:ℝ)*(auxLabel k:ℝ) ≤ (auxLabel (k+1):ℝ) := by exact_mod_cast h
    linarith

private theorem aux_sum_bound (H : ℕ) :
    (∑ j ∈ (Finset.range (H+1)).filter auxOnly, (j:ℝ)) ≤ 2*(H:ℝ) := by
  let A := (Finset.range (H+1)).filter auxOnly
  let I := (Finset.range (H+1)).filter (fun i => auxLabel i ≤ H)
  have hAI : A = I.image auxLabel := by
    ext j
    simp only [A,I,Finset.mem_filter,Finset.mem_range,Finset.mem_image,auxOnly]
    constructor
    · rintro ⟨hj, i, rfl⟩
      have hi : i ≤ auxLabel i := auxLabel_strictMono.le_apply
      exact ⟨i,⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨i,⟨hi,hj⟩,rfl⟩
      exact ⟨by omega,⟨i,rfl⟩⟩
  change (∑ j ∈ A, (j:ℝ)) ≤ _
  rw [hAI,Finset.sum_image (fun _ _ _ _ h => auxLabel_strictMono.injective h)]
  by_cases h : I.Nonempty
  · let K := I.max' h
    have hKm : K ∈ I := Finset.max'_mem I h
    have hKH : auxLabel K ≤ H := (Finset.mem_filter.mp hKm).2
    have hsub : I ⊆ Finset.range (K+1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I i hi))
    calc
      _ ≤ ∑ i ∈ Finset.range (K+1), (auxLabel i:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ 2*(auxLabel K:ℝ) := aux_prefix_bound K
      _ ≤ 2*(H:ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hKH)
  · have he : I=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he,Finset.sum_empty]
    positivity

private theorem categoryAlt_weight_bound (H : ℕ) :
    |∑ j ∈ (Finset.range (H+1)).filter PairLabel,
        (j:ℝ)*bitSign (categoryAlt j)| ≤ 4*((H:ℝ)+1) := by
  let M := (Finset.range (H+1)).filter mainLabel
  let A := (Finset.range (H+1)).filter auxOnly
  have hsplit : (Finset.range (H+1)).filter PairLabel = M ∪ A := by
    ext j
    simp only [M,A,Finset.mem_filter,Finset.mem_union,mainLabel,auxOnly,PairLabel]
    constructor
    · rintro ⟨hj,k,hk|hk⟩
      · exact Or.inl ⟨hj,k,hk⟩
      · exact Or.inr ⟨hj,k,hk⟩
    · rintro (⟨hj,k,hk⟩|⟨hj,k,hk⟩)
      · exact ⟨hj,k,Or.inl hk⟩
      · exact ⟨hj,k,Or.inr hk⟩
  have hd : Disjoint M A := by
    apply Finset.disjoint_left.mpr
    intro j hm ha
    exact main_aux_disjoint (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp ha).2
  rw [hsplit,Finset.sum_union hd]
  have hM : (∑ j ∈ M, (j:ℝ)*bitSign (categoryAlt j)) =
      ∑ j ∈ Finset.range (H+1), altMain j := by
    simp [M,altMain,Finset.sum_filter]
  have hA : |∑ j ∈ A, (j:ℝ)*bitSign (categoryAlt j)| ≤ 2*(H:ℝ) := by
    calc
      _ ≤ ∑ j ∈ A, |(j:ℝ)*bitSign (categoryAlt j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ A, (j:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),bitSign_abs,mul_one]
      _ ≤ _ := aux_sum_bound H
  calc
    _ ≤ |∑ j ∈ M, (j:ℝ)*bitSign (categoryAlt j)| +
        |∑ j ∈ A, (j:ℝ)*bitSign (categoryAlt j)| := abs_add_le _ _
    _ ≤ 2*((H:ℝ)+1)+2*(H:ℝ) := by rw [hM]; exact add_le_add (altMain_prefix H) hA
    _ ≤ _ := by linarith

private theorem category_tendsto_of_abs {f : ℕ → ℝ}
    (h : Tendsto (fun n => |f n|) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h e he
  refine ⟨N,?_⟩
  intro n hn
  have hh := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (abs_nonneg _)] at hh
  simpa only [Real.dist_eq,sub_zero] using hh

theorem categoryAlt_tendsto :
    Tendsto (weightedMean categoryAlt) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hcast
  have hinvsq : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hlim : Tendsto (fun n : ℕ => 4*((Real.sqrt (n:ℝ))⁻¹+(n:ℝ)⁻¹)) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(4:ℝ))).mul (hinvsq.add hinv) using 1; norm_num
  have hbound : ∀ᶠ n : ℕ in atTop, |weightedMean categoryAlt n| ≤
      4*((Real.sqrt (n:ℝ))⁻¹+(n:ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hs : (Nat.sqrt n:ℝ) ≤ Real.sqrt (n:ℝ) := by
      apply (Real.le_sqrt (Nat.cast_nonneg _) hn0.le).2
      exact_mod_cast Nat.sqrt_le' n
    unfold weightedMean
    rw [abs_div,abs_of_nonneg hn0.le]
    calc
      _ ≤ 4*((Nat.sqrt n:ℝ)+1)/(n:ℝ) :=
        div_le_div_of_nonneg_right (categoryAlt_weight_bound (Nat.sqrt n)) hn0.le
      _ ≤ 4*(Real.sqrt (n:ℝ)+1)/(n:ℝ) := by gcongr
      _ = _ := by rw [mul_div_assoc,add_div,Real.sqrt_div_self,one_div]
  have hzero : Tendsto (fun n : ℕ => |weightedMean categoryAlt n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim
  exact category_tendsto_of_abs hzero

/-- Altering finitely many signs cannot change the eventual weighted mean. -/
theorem category_weighted_finite_change {η θ : ℕ → Bool} (K : ℕ)
    (hEq : ∀ j ≥ K, η j = θ j)
    (hθ : Tendsto (weightedMean θ) atTop (𝓝 0)) :
    Tendsto (weightedMean η) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      |weightedMean η n - weightedMean θ n| ≤ 2*(K:ℝ)^2/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let S := (Finset.range (Nat.sqrt n+1)).filter PairLabel
    let T := S.filter (fun j => j < K)
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hsum : (∑ j ∈ S, ((j:ℝ)*bitSign (η j) - (j:ℝ)*bitSign (θ j))) =
        ∑ j ∈ T, ((j:ℝ)*bitSign (η j) - (j:ℝ)*bitSign (θ j)) := by
      have hsf : (∑ j ∈ T, ((j:ℝ)*bitSign (η j) - (j:ℝ)*bitSign (θ j))) =
          ∑ j ∈ S, if j < K then ((j:ℝ)*bitSign (η j) - (j:ℝ)*bitSign (θ j)) else 0 := by
        unfold T
        rw [Finset.sum_filter]
      rw [hsf]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j < K
      · simp [h]
      · simp [h,hEq j (Nat.le_of_not_gt h)]
    have hcard : T.card ≤ K := by
      have hh : T ⊆ Finset.range K := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      simpa using Finset.card_le_card hh
    have hcr : (T.card:ℝ) ≤ (K:ℝ) := by exact_mod_cast hcard
    unfold weightedMean
    change |(∑ j ∈ S,(j:ℝ)*bitSign (η j))/(n:ℝ) -
      (∑ j ∈ S,(j:ℝ)*bitSign (θ j))/(n:ℝ)| ≤ _
    rw [← sub_div,← Finset.sum_sub_distrib,hsum,abs_div,abs_of_nonneg hn0.le]
    apply div_le_div_of_nonneg_right _ hn0.le
    calc
      _ ≤ ∑ j ∈ T, |(j:ℝ)*bitSign (η j) - (j:ℝ)*bitSign (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T, (2*(K:ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjK : j < K := (Finset.mem_filter.mp hj).2
        have hjr : (j:ℝ) ≤ (K:ℝ) := by exact_mod_cast hjK.le
        rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
        have hs : |bitSign (η j)-bitSign (θ j)|≤2 := by
          cases η j <;> cases θ j <;> norm_num [bitSign]
        calc
          _ ≤ (j:ℝ)*2 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
          _ ≤ _ := by linarith
      _ = (T.card:ℝ)*(2*(K:ℝ)) := by simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcr (show 0≤2*(K:ℝ) by positivity)]
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hlim : Tendsto (fun n : ℕ => 2*(K:ℝ)^2/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=2*(K:ℝ)^2)).mul hinv
  have habs : Tendsto (fun n => |weightedMean η n-weightedMean θ n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim
  have hd : Tendsto (fun n => weightedMean η n-weightedMean θ n) atTop (𝓝 0) :=
    category_tendsto_of_abs habs
  have he := hd.add hθ
  simpa only [sub_add_cancel,add_zero] using he

private theorem block_last_half_large (k : ℕ) :
    (∑ j ∈ (Finset.range (blockHi k+1)).filter PairLabel, (j:ℝ)) ≥
      (blockHi k:ℝ)^2/4 := by
  let U := blockHi k
  let L := blockLo k
  have hL : 4 ≤ L := blockLo_ge_four k
  have hU : U=L^2 := rfl
  obtain ⟨q,hq⟩ := blockHi_even k
  change U=q+q at hq
  have hLq : L ≤ q := by
    have hh : 2*L ≤ L^2 := by nlinarith [Nat.zero_le L,Nat.zero_le (L^2)]
    omega
  let T := Finset.Ico q U
  have hsub : T ⊆ (Finset.range (U+1)).filter PairLabel := by
    intro j hj
    have hh := Finset.mem_Ico.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      main_pairLabel (k:=k) ⟨hLq.trans hh.1,hh.2⟩⟩
  have hc : T.card=q := by
    dsimp [T]
    rw [Nat.card_Ico]
    omega
  have hqr : (U:ℝ)=(q:ℝ)+(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ (q:ℝ)^2 := by rw [hqr]; ring_nf; exact le_rfl
    _ = ∑ j ∈ T, (q:ℝ) := by rw [Finset.sum_const,hc,nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ T, (j:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast (Finset.mem_Ico.mp hj).1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- The all-equal sign pattern on the actual labels cannot have zero weighted mean. -/
theorem category_not_constant_mean {η : ℕ → Bool} (b : Bool)
    (hall : ∀ j, PairLabel j → η j=b) :
    ¬ Tendsto (weightedMean η) atTop (𝓝 0) := by
  intro h
  have htime : Tendsto (fun k => blockHi k * blockHi k) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) blockHi_tendsto
    exact Nat.le_mul_self _
  have hlim := h.comp htime
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hlim (1/8) (by norm_num)
  let U := blockHi K
  have hU : 0 < (U:ℝ) := by exact_mod_cast blockHi_pos K
  have hmain := block_last_half_large K
  have hsum : (∑ j ∈ (Finset.range (U+1)).filter PairLabel,(j:ℝ)*bitSign (η j)) =
      (∑ j ∈ (Finset.range (U+1)).filter PairLabel,(j:ℝ))*bitSign b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hall j (Finset.mem_filter.mp hj).2]
  have hbig : 1/4 ≤ |weightedMean η (U*U)| := by
    unfold weightedMean
    rw [Nat.sqrt_eq,hsum,abs_div,abs_mul,bitSign_abs,mul_one]
    push_cast
    have hnon : 0≤ ∑ j ∈ (Finset.range (U+1)).filter PairLabel,(j:ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [abs_of_nonneg hnon,abs_of_nonneg (by positivity : 0≤(U:ℝ)*(U:ℝ))]
    apply (le_div_iff₀ (mul_pos hU hU)).mpr
    change (blockHi K:ℝ)^2/4 ≤ _ at hmain
    nlinarith
  have hsmall : |weightedMean η (U*U)| < 1/8 := by
    simpa only [Function.comp_def,Real.dist_eq,sub_zero,U] using hK K le_rfl
  linarith

end ErdosHanani1962
