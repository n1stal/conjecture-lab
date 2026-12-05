module
public import EH1962P1Excursion

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- One-sided estimates at indices having the relevant deviation sign
extend to every index by the exact area recurrence. -/
theorem state_area_ratio_tendsto {d T : ℕ → ℝ}
    (hstep : ∀ n : ℕ, 1 ≤ n → T n=T (n-1)+d n)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, 0 ≤ d k → T k ≤ ε*(k:ℝ))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, d k ≤ 0 → -ε*(k:ℝ) ≤ T k) :
    Tendsto (fun n : ℕ => T n/(n:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := ε/2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((hu c hc).and (hl c hc))
  have henvelope : ∀ n : ℕ, K ≤ n → 
      min (T K) (-c*(n:ℝ)) ≤ T n ∧ T n ≤ max (T K) (c*(n:ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have he : K=0 := by omega
      subst K
      exact ⟨min_le_left _ _,le_max_left _ _⟩
    | succ n ih =>
      intro hn
      by_cases hprev : K ≤ n
      · obtain ⟨hlo,hhi⟩ := ih hprev
        have hT := hstep (n+1) (by omega)
        rw [show n+1-1=n by omega] at hT
        obtain ⟨hup,hdown⟩ := hK (n+1) hn
        have hncast : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ n)
        have hmul := mul_le_mul_of_nonneg_left hncast hc.le
        have hmin : min (T K) (-c*((n+1:ℕ):ℝ)) ≤ min (T K) (-c*(n:ℝ)) :=
          min_le_min le_rfl (by linarith)
        have hmax : max (T K) (c*(n:ℝ)) ≤ max (T K) (c*((n+1:ℕ):ℝ)) :=
          max_le_max le_rfl hmul
        constructor
        · by_cases hdn : d (n+1) ≤ 0
          · exact (min_le_right _ _).trans (hdown hdn)
          · exact (hmin.trans hlo).trans (by linarith)
        · by_cases hdn : 0 ≤ d (n+1)
          · exact (hup hdn).trans (le_max_right _ _)
          · exact (show T (n+1) ≤ T n by linarith).trans (hhi.trans hmax)
      · have he : n+1=K := by omega
        rw [he]
        exact ⟨min_le_left _ _,le_max_left _ _⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (|T K|/c)
  refine ⟨max K (max N 1),fun n hn => ?_⟩
  have hnK : K ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnNr : (N:ℝ) ≤ n := by exact_mod_cast hnN
  have ht : |T K| ≤ c*(n:ℝ) := by
    have h := (div_le_iff₀ hc).mp (hN.le.trans hnNr)
    linarith
  obtain ⟨hlo,hhi⟩ := henvelope n hnK
  have hTK := abs_le.mp ht
  rw [min_eq_right (by linarith [hTK.1] : -c*(n:ℝ) ≤ T K)] at hlo
  rw [max_eq_right hTK.2] at hhi
  have habs : |T n| ≤ c*(n:ℝ) := abs_le.mpr ⟨by linarith,hhi⟩
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hnpos]
  exact ((div_le_iff₀ hnpos).mpr habs).trans_lt (by dsimp [c]; linarith)

/-- Actual signs attaining any prescribed finite target under the known
C=2 sufficient condition. This direction is credited to Erdős–Hanani. -/
theorem steering_cesaro_tendsto {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    (hD : Divergent a) (hF : ForwardMass 2 a) (L : ℝ) :
    Tendsto (cesaro a (steerSigns a (tolerance a) L)) atTop (𝓝 L) := by
  let δ := tolerance a
  let d := steerD a δ L
  let T := steerT a δ L
  have hδ : ∀ n, 0 < δ n := tolerance_pos a
  have hδlim : Tendsto δ atTop (𝓝 0) := tolerance_tendsto hF
  have hW : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 
      (0 < a n → 2*a n+δ n < forwardWindow a n (δ n)) :=
    tolerance_eventually_eligible hF
  have hstep : ∀ n : ℕ, 1 ≤ n → 
      d n-d (n-1)=a n ∨ d n-d (n-1) = -a n := steerD_disj
  have hTstep : ∀ n : ℕ, 1 ≤ n → T n=T (n-1)+d n :=
    fun n hn => steerT_step a δ L hn
  have hP : ∀ n : ℕ, 1 ≤ n → d (n-1) < d n → 0 ≤ d n → 
      T (n-1) ≤ 0 ∧ 0 < a n ∧ d n < 2*a n+δ n :=
    fun n hn hu hp => steerD_up n hn (ha n hn) (hδ n) hu hp
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, 0 ≤ d k → T k ≤ ε*(k:ℝ) :=
    upper_excursion ha hD hδ hδlim hW hstep hTstep hP
  let d' : ℕ → ℝ := fun n=> -d n
  let T' : ℕ → ℝ := fun n=> -T n
  have hstep' : ∀ n : ℕ, 1 ≤ n → 
      d' n-d' (n-1)=a n ∨ d' n-d' (n-1) = -a n := by
    intro n hn
    rcases hstep n hn with he | he
    · right
      dsimp [d']
      linarith
    · left
      dsimp [d']
      linarith
  have hTstep' : ∀ n : ℕ, 1 ≤ n → T' n=T' (n-1)+d' n := by
    intro n hn
    dsimp [T',d']
    linarith [hTstep n hn]
  have hP' : ∀ n : ℕ, 1 ≤ n → d' (n-1) < d' n → 0 ≤ d' n → 
      T' (n-1) ≤ 0 ∧ 0 < a n ∧ d' n < 2*a n+δ n := by
    intro n hn hinc hpost
    change -d (n-1) <  -d n at hinc
    change 0 ≤ -d n at hpost
    obtain ⟨hprev,hap,hb⟩ := steerD_down (a:=a) (δ:=δ) (L:=L)
      n hn (ha n hn) (hδ n) (by change d n < d (n-1); linarith)
      (by change d n ≤ 0; linarith)
    change 0 < T (n-1) at hprev
    change -d n < 2*a n+δ n at hb
    exact ⟨by dsimp [T']; linarith,hap,hb⟩
  have hdown' : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, 0 ≤ d' k → T' k ≤ ε*(k:ℝ) :=
    upper_excursion ha hD hδ hδlim hW hstep' hTstep' hP'
  have hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, d k ≤ 0 → -ε*(k:ℝ) ≤ T k := by
    intro ε hε
    filter_upwards [hdown' ε hε] with k hk
    intro hd
    have h := hk (by dsimp [d']; linarith)
    dsimp [T'] at h
    linarith
  have hlim := state_area_ratio_tendsto hTstep hu hl
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M,hM⟩ := hlim ε hε
  refine ⟨max M 1,fun n hn => ?_⟩
  have hnM : M ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h := hM n hnM
  rw [Real.dist_eq,sub_zero] at h
  change |steerT a δ L n/(n:ℝ)|<ε at h
  rw [steerT_eq_cesaro a δ L hn1] at h
  simpa [Real.dist_eq,δ] using h

/-- The C=2 direction of the exact sharp-constant theorem (1962 Theorem 2),
proved here from the actual state construction, not assumed. -/
theorem sufficient_two : SufficientConstant 2 := by
  intro a ha hD hF
  ext L
  constructor
  · intro _
    exact Set.mem_univ L
  · intro _
    exact ⟨steerSigns a (tolerance a) L,steerSigns_signed _ _ _,
      steering_cesaro_tendsto ha hD hF L⟩

end ErdosHanani1962
