module
public import EG1979HarmonicBase

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Filter
open scoped BigOperators Topology

/-- A finite Abel-summation correction: the next term changes this by
(count(N)−cN)/(N(N+1)), giving monotonicity whenever the count has a
linear lower bound. -/
private def correction (A : Set ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  mass A n - c*mass Set.univ n - ((count A n:ℝ)-c*(n:ℝ))/(n:ℝ)

private theorem correction_succ (A : Set ℕ) (c : ℝ) {n : ℕ} (hn : 0<n) :
    correction A c (n+1) = correction A c n +
      ((count A n:ℝ)-c*(n:ℝ))/((n:ℝ)*((n+1:ℕ):ℝ)) := by
  classical
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hn1 : ((n+1:ℕ):ℝ)≠0 := by positivity
  unfold correction
  rw [mass_succ A, mass_succ Set.univ, count_succ_real]
  simp only [Set.mem_univ, ite_true]
  by_cases ha : n+1∈A
  · simp only [ha, ite_true]
    field_simp [hn',hn1]
    push_cast
    ring
  · simp only [ha, ite_false]
    field_simp [hn',hn1]
    push_cast
    ring

/-- An eventual ordinary-density lower bound transfers to every strictly
smaller eventual logarithmic-density bound. No existence of a density
is required for the input set. -/
theorem eventual_density_lower_to_logLower {A : Set ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, c≤density A n) :
    ∀ ε>0, ∀ᶠ n in atTop, c-ε≤logDensity A n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let N₀ := max 1 N
  have hN₀ : 0<N₀ := by dsimp [N₀]; omega
  have hdev : ∀ n≥N₀, 0≤(count A n:ℝ)-c*(n:ℝ) := by
    intro n hn
    have hnp : (0:ℝ)<(n:ℝ) := by
      exact_mod_cast hN₀.trans_le hn
    have hNn : N≤n := (le_max_right 1 N).trans hn
    have hb := hN n hNn
    change c≤(count A n:ℝ)/(n:ℝ) at hb
    exact sub_nonneg.mpr ((le_div_iff₀ hnp).1 hb)
  have hmono : ∀ n≥N₀, correction A c N₀ ≤ correction A c n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      rw [correction_succ A c (hN₀.trans_le hn)]
      exact le_add_of_nonneg_right (div_nonneg (hdev n hn) (by positivity))
  have ht1 := (tendsto_const_nhds (x:=c)).mul logDensity_univ_tendsto
  have ht2 := (tendsto_const_nhds (x:=correction A c N₀)).div_atTop tendsto_log_nat
  have ht : Tendsto (fun n : ℕ => c*logDensity Set.univ n +
      correction A c N₀/Real.log (n:ℝ)) atTop (𝓝 c) := by
    simpa only [mul_one,add_zero] using ht1.add ht2
  intro ε hε
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2:ℕ),
    (tendsto_order.1 ht).1 (c-ε) (by linarith)] with n hn hn2 hlim
  have hq := hmono n hn
  have hs : 0≤((count A n:ℝ)-c*(n:ℝ))/(n:ℝ) := div_nonneg (hdev n hn) (by positivity)
  have hraw : c*mass Set.univ n+correction A c N₀≤mass A n := by
    unfold correction at hq
    unfold correction
    linarith only [hq,hs]
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos
    (by exact_mod_cast (show 1<n by omega))
  have hquot := (div_le_div_iff_of_pos_right hlog).2 hraw
  rw [add_div, mul_div_assoc] at hquot
  exact hlim.le.trans hquot

/-- The corresponding eventual upper-bound transfer by complementation. -/
theorem eventual_density_upper_to_logUpper {A : Set ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, density A n≤c) :
    ∀ ε>0, ∀ᶠ n in atTop, logDensity A n≤c+ε := by
  have hc : ∀ᶠ n in atTop, 1-c≤density Aᶜ n := by
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hp
    have he := density_compl_add (A:=A) (show 0<n by omega)
    linarith only [hn,he]
  intro ε hε
  filter_upwards [eventual_density_lower_to_logLower hc (ε/2) (by positivity),
    (tendsto_order.1 logDensity_univ_tendsto).2 (1+ε/2) (by linarith)] with n hn hH
  have he := logDensity_compl_add A n
  linarith only [hn,hH,he]

/-- When the natural density exists, its logarithmic density exists and
is the same. This is the usual Abel transfer, proved above by finite sums. -/
theorem density_to_logDensity {A : Set ℕ} {c : ℝ}
    (h : Tendsto (density A) atTop (𝓝 c)) :
    Tendsto (logDensity A) atTop (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hc : ∀ᶠ n in atTop, (a+c)/2≤density A n :=
      ((tendsto_order.1 h).1 ((a+c)/2) (by linarith)).mono (fun _ hn => hn.le)
    filter_upwards [eventual_density_lower_to_logLower hc ((c-a)/4) (by linarith)] with n hn
    linarith only [ha,hn]
  · intro b hb
    have hc : ∀ᶠ n in atTop, density A n≤(b+c)/2 :=
      ((tendsto_order.1 h).2 ((b+c)/2) (by linarith)).mono (fun _ hn => hn.le)
    filter_upwards [eventual_density_upper_to_logUpper hc ((b-c)/4) (by linarith)] with n hn
    linarith only [hb,hn]

end ErdosGraham1979
