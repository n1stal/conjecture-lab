module
public import EG1979Witness
public import EG1979UpperWitness
public import EG1979HarmonicTransfer
public import EG1979MassDual
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Filter Finset
open scoped BigOperators Topology

theorem evenThree_infinite : evenThree.Infinite := by
  have hi : Function.Injective (fun j:ℕ => (3:ℕ)^(2*j)) := by
    intro i j hij
    have h := Nat.pow_right_injective (a:=3) (by decide) hij
    omega
  apply Set.infinite_of_injective_forall_mem hi
  intro j
  have hv : padicValNat 3 ((3:ℕ)^(2*j)) = 2*j := by
    rw [Nat.padicValNat_def,multiplicity_base_pow (by decide : 1<(3:ℕ))]
  refine ⟨by positivity,?_⟩
  rw [hv]
  exact ⟨j,by omega⟩

theorem upperWitness_infinite : upperWitness.Infinite := by
  have hm : StrictMono upperCutoff := by
    intro i j hij
    have hs := blockScale_strictMono hij
    unfold upperCutoff
    omega
  apply Set.infinite_of_injective_forall_mem hm.injective
  intro j
  refine ⟨j,Or.inr ⟨?_,le_rfl⟩⟩
  unfold upperCutoff
  have h := blockScale_pos j
  omega

theorem evenThree_logDensity_tendsto :
    Tendsto (logDensity evenThree) atTop (𝓝 (3/4:ℝ)) :=
  density_to_logDensity evenThree_density_tendsto

/-- No positive integer triple-free set has upper logarithmic density
above 3/4, without requiring any of its ordinary densities to exist. -/
theorem tripleFree_logDensity_eventual_upper {A : Set ℕ} (hA : TripleFree A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, logDensity A n ≤ (3/4:ℝ)+ε := by
  have hs := logMass_div_three_tendsto evenThree_logDensity_tendsto
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_order.1 hs).1 ((3/4:ℝ)-ε) (by linarith),
    (tendsto_order.1 logDensity_univ_tendsto).2 (1+ε/2) (by linarith)] with n hn heven huniv
  have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hdu := (div_le_div_iff_of_pos_right hp).2 (mass_dual_bound hA n)
  have hquot : (mass evenThree (n/3)/Real.log (n:ℝ))/3 ≤ logDensity Aᶜ n := by
    unfold logDensity
    convert hdu using 1; ring
  have hsum := logDensity_compl_add A n
  linarith only [heven,huniv,hquot,hsum,hε]

theorem tripleFree_logDensity_limsup_le {A : Set ℕ} (hA : TripleFree A) :
    limsup (logDensity A) atTop ≤ (3/4:ℝ) := by
  have hlow : ∀ᶠ n:ℕ in atTop, 0 ≤ logDensity A n := by
    classical
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    unfold logDensity
    apply div_nonneg _ (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega)))
    unfold mass
    apply Finset.sum_nonneg
    intro k _
    split <;> positivity
  have hc : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) (logDensity A) :=
    isCoboundedUnder_le_of_eventually_le _ hlow
  by_contra hn
  have hlt : (3/4:ℝ) < limsup (logDensity A) atTop := lt_of_not_ge hn
  let ε : ℝ := (limsup (logDensity A) atTop-(3/4:ℝ))/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hu := limsup_le_of_le hc (tripleFree_logDensity_eventual_upper hA hε)
  dsimp [ε] at hu
  linarith

theorem tripleFree_eventual_density_lower_le {A : Set ℕ} (hA : TripleFree A)
    {c : ℝ} (hc : ∀ᶠ n in atTop, c ≤ density A n) : c ≤ (3/4:ℝ) := by
  by_contra hn
  have hlt : (3/4:ℝ)<c := lt_of_not_ge hn
  let ε : ℝ := (c-(3/4:ℝ))/3
  have hε : 0<ε := by dsimp [ε]; linarith
  have hl := eventual_density_lower_to_logLower hc ε hε
  have hu := tripleFree_logDensity_eventual_upper hA hε
  obtain ⟨n,h⟩ := (hl.and hu).exists
  have h1 := h.1
  have h2 := h.2
  dsimp [ε] at h1 h2
  linarith

theorem tripleFree_density_liminf_le {A : Set ℕ} (hA : TripleFree A) :
    liminf (density A) atTop ≤ (3/4:ℝ) := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (density A) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (density_nonneg A))
  apply liminf_le_of_le hb
  intro c hc
  exact tripleFree_eventual_density_lower_le hA hc

/-- The exact greatest existing natural density, for infinite sets in
the original Erdős–Graham question (1979 p.336 and 1980 p.20). -/
theorem max_natural_density :
    IsGreatest {c : ℝ | ∃ A : Set ℕ, A.Infinite ∧ TripleFree A ∧
      Tendsto (density A) atTop (𝓝 c)} (3/4:ℝ) := by
  refine ⟨⟨evenThree,evenThree_infinite,evenThree_free,evenThree_density_tendsto⟩,?_⟩
  intro c hc
  obtain ⟨A,_,hA,h⟩ := hc
  simpa only [h.liminf_eq] using tripleFree_density_liminf_le hA

/-- Stronger sharp lower-asymptotic-density endpoint, with no existence
of natural density required of arbitrary competitors. -/
theorem max_lower_density :
    IsGreatest {c : ℝ | ∃ A : Set ℕ, A.Infinite ∧ TripleFree A ∧
      liminf (density A) atTop = c} (3/4:ℝ) := by
  refine ⟨⟨evenThree,evenThree_infinite,evenThree_free,evenThree_density_tendsto.liminf_eq⟩,?_⟩
  intro c hc
  obtain ⟨A,_,hA,h⟩ := hc
  simpa only [h] using tripleFree_density_liminf_le hA

/-- Stronger sharp upper-logarithmic-density endpoint. -/
theorem max_upper_log_density :
    IsGreatest {c : ℝ | ∃ A : Set ℕ, A.Infinite ∧ TripleFree A ∧
      limsup (logDensity A) atTop = c} (3/4:ℝ) := by
  refine ⟨⟨evenThree,evenThree_infinite,evenThree_free,evenThree_logDensity_tendsto.limsup_eq⟩,?_⟩
  intro c hc
  obtain ⟨A,_,hA,h⟩ := hc
  simpa only [h] using tripleFree_logDensity_limsup_le hA

/-- The two literal infinite-set questions in the primary text are
answered: 3/4 is the greatest existing natural density, and upper
ordinary density can be strictly greater. This is not the numbered
finite-limit irrationality problem. -/
theorem erdos_graham1979_infinite_density_questions :
    IsGreatest {c : ℝ | ∃ A : Set ℕ, A.Infinite ∧ TripleFree A ∧
      Tendsto (density A) atTop (𝓝 c)} (3/4:ℝ) ∧
    ∃ A : Set ℕ, A.Infinite ∧ TripleFree A ∧
      (3/4:ℝ) < limsup (density A) atTop := by
  refine ⟨max_natural_density,upperWitness,upperWitness_infinite,upperWitness_free,?_⟩
  exact (show (3/4:ℝ)<7/9 by norm_num).trans_le upperWitness_limsup_ge

end ErdosGraham1979

#print axioms ErdosGraham1979.erdos_graham1979_infinite_density_questions
#print axioms ErdosGraham1979.max_natural_density
#print axioms ErdosGraham1979.max_lower_density
#print axioms ErdosGraham1979.max_upper_log_density
#print axioms ErdosGraham1979.upper_density_can_be_larger
#print axioms ErdosGraham1979.mass_dual_bound
