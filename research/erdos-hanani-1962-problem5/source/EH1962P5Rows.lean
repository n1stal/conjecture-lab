module
public import EH1962P5RowsMass

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

def normalizedBad (η : ℕ → Bool) (n : ℕ) : ℝ :=
  badMass η ((Nat.sqrt n+1)/2)/(n:ℝ)

theorem normalizedBad_nonneg (η : ℕ → Bool) (n : ℕ) : 0 ≤ normalizedBad η n :=
  div_nonneg (badMass_nonneg _ _) (Nat.cast_nonneg _)

/-- Elementary square-root error bound for the unfinished and auxiliary pairs. -/
theorem sqrtPrefix_ratio_tendsto :
    Tendsto (fun n : ℕ => ((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n:ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn
  have hi : Tendsto (fun n:ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hj : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hh : Tendsto (fun n:ℕ => (Real.sqrt (n:ℝ))⁻¹+(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hi.add hj
  apply squeeze_zero' (Eventually.of_forall (fun n:ℕ => by positivity)) _ hh
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn'
  have hle : (Nat.sqrt n:ℝ) ≤ Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
    exact_mod_cast Nat.sqrt_le' n
  push_cast
  rw [add_div,← Real.sqrt_div_self,← one_div]
  have hmul := div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
  linarith

theorem weightedMean_error_tendsto {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) :
    Tendsto (fun n => weightedMean η n - normalizedBad η n) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => 6*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (6:ℝ))).mul sqrtPrefix_ratio_tendsto
    simpa only [mul_zero,mul_div_assoc] using h
  have hnorm : Tendsto (fun n => |weightedMean η n-normalizedBad η n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall
      (fun n => weightedMean_close hr n)) hbound
  rw [Metric.tendsto_atTop] at hnorm ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hnorm ε hε
  refine ⟨N,fun n hn => ?_⟩
  simpa [Real.dist_eq,abs_abs] using hN n hn

/-- If all witness rows are hit, all the first R rows are hit by one finite stage. -/
theorem first_rows_seen {y : ℕ → ℕ → Bool} (hy : ∀ r, ∃ m, y r m=true) (R : ℕ) :
    ∃ K, R ≤ K ∧ ∀ r < R, ∃ m ≤ K, y r m=true := by
  induction R with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ R ih =>
    obtain ⟨K,hK,hrows⟩ := ih
    obtain ⟨m,hm⟩ := hy R
    let K' := max (K+1) m
    refine ⟨K',by dsimp [K']; omega,?_⟩
    intro r hr
    by_cases he : r=R
    · exact ⟨m,le_max_right _ _,by simpa [he] using hm⟩
    · obtain ⟨m',hm',hval⟩ := hrows r (by omega)
      exact ⟨m',hm'.trans (le_trans (by omega) (le_max_left _ _)),hval⟩

theorem late_bad_dvd {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) {R K : ℕ} (hRK : R ≤ K)
    (hseen : ∀ r < R, ∃ m ≤ K, y r m=true) :
    ∀ h, MainBad η h → h < blockHi K ∨ (2:ℕ)^R ∣ h := by
  intro h hb
  by_cases hh : h < blockHi K
  · exact Or.inl hh
  · right
    obtain ⟨⟨k,hk⟩,hbit⟩ := hb
    have hKk : K ≤ k := by
      by_contra! hc
      have hle := blockHi_strictMono.monotone hc.le
      have hlt := hk.2
      omega
    apply not_rowSlot_below_dvd
    intro r hrR hslot
    obtain ⟨m,hm,hval⟩ := hseen r hrR
    have hfalse := (hr k h hk).2.mpr ⟨r,by omega,hslot,m,hm.trans hKk,hval⟩
    rw [hbit] at hfalse
    contradiction

theorem pow_two_ge_succ (R : ℕ) : R+1 ≤ (2:ℕ)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ]
    omega

/-- Finite normalized upper bound from the progression count. -/
theorem normalizedBad_upper {η : ℕ → Bool} (B d : ℕ) (hd : 0 < d)
    (hbad : ∀ h, MainBad η h → h < B ∨ d ∣ h) {n : ℕ} (hn : 1 ≤ n) :
    normalizedBad η n ≤ 5/(d:ℝ) + ((4*(B:ℝ)+1)*(B:ℝ))/(n:ℝ) +
      5*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ) := by
  let H := Nat.sqrt n
  let M := (H+1)/2
  let C := (4*(B:ℝ)+1)*(B:ℝ)
  have hH : 1 ≤ H := by
    dsimp [H]
    exact Nat.le_sqrt.mpr (by simpa using hn)
  have hMH : M ≤ H := by dsimp [M]; omega
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hMr : (M:ℝ) ≤ H := by exact_mod_cast hMH
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHsq : (H:ℝ)^2 ≤ n := by
    dsimp [H]
    exact_mod_cast Nat.sqrt_le' n
  have hdiv : ((M/d:ℕ):ℝ) ≤ (H:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hdr).2
    exact_mod_cast ((Nat.div_mul_le_self M d).trans hMH)
  have hp := badMass_upper η B d M hd (fun h _ hh => hbad h hh)
  change badMass η M ≤ C+(4*(M:ℝ)+1)*((M/d:ℕ)+1) at hp
  have hp' : badMass η M ≤ C+5*(n:ℝ)/(d:ℝ)+5*(H:ℝ) := by
    calc
      _ ≤ C+(4*(M:ℝ)+1)*((M/d:ℕ)+1) := hp
      _ ≤ C+(5*(H:ℝ))*((H:ℝ)/(d:ℝ)+1) := by
        apply add_le_add le_rfl
        apply mul_le_mul
        · linarith
        · linarith
        · positivity
        · positivity
      _ = C+5*((H:ℝ)^2)/(d:ℝ)+5*(H:ℝ) := by ring
      _ ≤ _ := by
        have hh := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHsq (by norm_num : (0:ℝ) ≤ 5)) hdr.le
        linarith
  change badMass η M/(n:ℝ) ≤ 5/(d:ℝ)+C/(n:ℝ)+5*((H+1:ℕ):ℝ)/(n:ℝ)
  calc
    _ ≤ (C+5*(n:ℝ)/(d:ℝ)+5*(H:ℝ))/(n:ℝ) :=
      div_le_div_of_nonneg_right hp' hnr.le
    _ = 5/(d:ℝ)+C/(n:ℝ)+5*(H:ℝ)/(n:ℝ) := by
      field_simp ; ring
    _ ≤ _ := by
      push_cast
      have hh := div_le_div_of_nonneg_right
        (show 5*(H:ℝ) ≤ 5*((H:ℝ)+1) by linarith) hnr.le
      linarith

theorem normalizedBad_tendsto_of_rows {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) (hy : ∀ r, ∃ m, y r m=true) :
    Tendsto (normalizedBad η) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := exists_nat_gt (10/ε)
  let d : ℕ := 2^R
  have hd : 0 < d := by dsimp [d]; positivity
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hRd : (R:ℝ) ≤ d := by
    have hh : R ≤ d := (Nat.le_succ R).trans (pow_two_ge_succ R)
    exact_mod_cast hh
  have hsmall : 5/(d:ℝ)<ε/2 := by
    have h1 : 10<ε*(R:ℝ) := by
      have h := (div_lt_iff₀ hε).mp hR
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hRd hε.le
    apply (div_lt_iff₀ hdr).2
    nlinarith
  obtain ⟨K,hRK,hseen⟩ := first_rows_seen hy R
  let B := blockHi K
  let C := (4*(B:ℝ)+1)*(B:ℝ)
  have hbad : ∀ h, MainBad η h → h < B ∨ d ∣ h := late_bad_dvd hr hRK hseen
  have hi : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n:ℕ => C/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=C)).mul hi
  have hs : Tendsto (fun n:ℕ => 5*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using
      (tendsto_const_nhds (x:=(5:ℝ))).mul sqrtPrefix_ratio_tendsto
  have ht : Tendsto (fun n:ℕ => C/(n:ℝ)+5*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa using hc.add hs
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N,hN⟩ := ht (ε/2) (by linarith)
  refine ⟨max N 1,fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have htail := hN n hnN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by dsimp [C]; positivity)] at htail
  have hb := normalizedBad_upper B d hd hbad hn1
  change normalizedBad η n ≤ 5/(d:ℝ)+C/(n:ℝ)+5*((Nat.sqrt n+1:ℕ):ℝ)/(n:ℝ) at hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (normalizedBad_nonneg _ _)]
  linarith

theorem normalizedBad_not_tendsto_of_missing {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) {r : ℕ} (hm : ∀ m, y r m ≠ true) :
    ¬ Tendsto (normalizedBad η) atTop (𝓝 0) := by
  intro hlim
  let N : ℕ → ℕ := fun k=>blockHi k^2
  have hNmono : StrictMono N := by
    intro i j hij
    dsimp [N]
    have hh := blockHi_strictMono hij
    gcongr
  have ht := hlim.comp hNmono.tendsto_atTop
  let d : ℝ := 2^(r+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let ε : ℝ := 1/(4*d)
  have hε : 0<ε := by dsimp [ε]; positivity
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨K,hK⟩ := ht ε hε
  let k := max K (r+1)
  have hkK : K ≤ k := le_max_left _ _
  have hrk : r < k := (Nat.lt_succ_self r).trans_le (le_max_right _ _)
  have hsmall := hK k hkK
  change dist (normalizedBad η (N k)) 0<ε at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (normalizedBad_nonneg _ _)] at hsmall
  have hB := badMass_lower_missing hr hrk hm
  let U := blockHi k
  have hs : Nat.sqrt (N k)=U := Nat.sqrt_eq' _
  have hHalf : (U+1)/2=U/2 := by
    obtain ⟨v,hv⟩ := blockHi_even k
    change U=v+v at hv
    omega
  have hlow : ε ≤ normalizedBad η (N k) := by
    unfold normalizedBad
    rw [hs,hHalf]
    have hNp : (0:ℝ) < N k := by
      exact_mod_cast (show 0 < N k from pow_pos (blockHi_pos k) 2)
    apply (le_div_iff₀ hNp).2
    have hn : (N k:ℝ)=(U:ℝ)^2 := by dsimp [N,U]; push_cast; rfl
    rw [hn]
    dsimp [ε,d]
    have hc : (U:ℝ)^2/(4*(2^(r+1):ℕ)) ≤ badMass η (U/2) := hB
    push_cast at hc
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hc
  exact (not_lt_of_ge hlow) hsmall

/-- The actual signed pair excursion mean tends to zero exactly when every
witness row contains a true bit. -/
theorem weightedMean_zero_iff_rows {η : ℕ → Bool} {y : ℕ → ℕ → Bool}
    (hr : RowRules η y) :
    Tendsto (weightedMean η) atTop (𝓝 0) ↔ ∀ r, ∃ m, y r m=true := by
  have he := weightedMean_error_tendsto hr
  constructor
  · intro h
    have hb : Tendsto (normalizedBad η) atTop (𝓝 0) := by
      convert h.sub he using 1
      · funext n
        ring
      · norm_num
    intro r
    by_contra! hm
    exact normalizedBad_not_tendsto_of_missing hr hm hb
  · intro h
    have hb := normalizedBad_tendsto_of_rows hr h
    convert he.add hb using 1
    · funext n
      ring
    · norm_num

end ErdosHanani1962
