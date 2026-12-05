module
public import ESSPrescribedRecurrence
public import ESSBernoulliTails
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
set_option maxHeartbeats 600000

noncomputable def pointMass (P:Finset ℕ) (k:ℕ) : ℝ :=
  eventProb P reciprocalBernoulli (fun S=>S.card=k)

lemma pointMass_nonneg (P:Finset ℕ) (k:ℕ) : 0≤pointMass P k :=
  eventProb_nonneg (fun p _=>reciprocalBernoulli_bounds p) _

theorem ess_bernoulli_mean_approx {T:ℕ} {P:Finset ℕ}
    (hT:0<T) (hP:∀p∈P,T<p) :
    harmMass P-(T:ℝ)⁻¹≤bernoulliMean P reciprocalBernoulli ∧
      bernoulliMean P reciprocalBernoulli≤harmMass P := by
  have hsq : (∑p∈P,((p:ℝ)⁻¹)^2)≤(T:ℝ)⁻¹ := by
    simpa only [inv_pow] using square_inverse_sum_tail T hT P hP
  have hlow : harmMass P-∑p∈P,((p:ℝ)⁻¹)^2≤bernoulliMean P reciprocalBernoulli := by
    unfold harmMass bernoulliMean
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp0:(0:ℝ)<p := by exact_mod_cast (show 0<p by have:=hP p hp;omega)
    have hp1:0<(p:ℝ)+1 := by linarith
    unfold reciprocalBernoulli
    field_simp
    nlinarith
  have hup : bernoulliMean P reciprocalBernoulli≤harmMass P := by
    unfold bernoulliMean harmMass
    apply Finset.sum_le_sum
    intro p hp
    exact reciprocalBernoulli_le_inv p (by have:=hP p hp;omega)
  exact ⟨by linarith,hup⟩

theorem ess_bernoulli_variance_le (P:Finset ℕ) :
    bernoulliVariance P reciprocalBernoulli≤bernoulliMean P reciprocalBernoulli := by
  unfold bernoulliVariance bernoulliMean
  apply Finset.sum_le_sum
  intro p _
  nlinarith [sq_nonneg (reciprocalBernoulli p)]

/-- Exact partition of the actual probability by natural selected count. -/
theorem pointMass_sum (P K:Finset ℕ) :
    (∑k∈K,pointMass P k)=eventProb P reciprocalBernoulli (fun S=>S.card∈K) := by
  classical
  unfold pointMass eventProb sampleAvg
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  by_cases h:S.card∈K
  · rw [Finset.sum_eq_single S.card]
    · simp [h]
    · intro b hb hne
      exact eventIndicator_neg (fun he=>hne he.symm)
    · exact fun hn=>False.elim (hn h)
  · rw [eventIndicator_neg h]
    exact Finset.sum_eq_zero (fun k hk=>eventIndicator_neg (fun he=>h (he ▸ hk)))

private theorem central_count_card (K:Finset ℕ) {h u:ℝ} (hu:1≤u)
    (hK:∀k∈K, |(k:ℝ)-h|≤3*u) : (K.card:ℝ)≤7*u := by
  by_cases hne:K.Nonempty
  · let a:=K.min' hne
    let b:=K.max' hne
    have ha:a∈K:=Finset.min'_mem _ _
    have hb:b∈K:=Finset.max'_mem _ _
    have hab:a≤b:=Finset.min'_le _ _ hb
    have hsub:K⊆Icc a b := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk,Finset.le_max' _ _ hk⟩
    have hc:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : (K.card:ℝ)≤((b+1-a:ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : a≤b+1),Nat.cast_add,Nat.cast_one] at hc'
    have hla: h-3*u≤(a:ℝ) := by linarith [(abs_le.mp (hK a ha)).1]
    have hub: (b:ℝ)≤h+3*u := by linarith [(abs_le.mp (hK b hb)).2]
    linarith
  · have he:K=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]
    linarith

/-- At least one count within three square-root units has the asserted
point probability. This is an exact finite Chebyshev and counting proof. -/
theorem ess_local_seed {T:ℕ} {P:Finset ℕ}
    (hT:100≤T) (hP:∀p∈P,T<p) (hh:1024≤harmMass P) :
    ∃ r:ℕ, |(r:ℝ)-harmMass P|≤3*Real.sqrt (harmMass P) ∧
      1/(10*Real.sqrt (harmMass P))≤pointMass P r := by
  classical
  let h:=harmMass P
  let u:=Real.sqrt h
  have hh':1024≤h:=hh
  have hu2:u^2=h:=Real.sq_sqrt (by linarith)
  have hu0:0≤u:=Real.sqrt_nonneg _
  have hu:32≤u := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<u+32 by positivity)]
  have huPos:0<u:=by linarith
  let μ:=bernoulliMean P reciprocalBernoulli
  let V:=bernoulliVariance P reciprocalBernoulli
  have hmu:=ess_bernoulli_mean_approx (show 0<T by omega) hP
  have hvar:V≤h := (ess_bernoulli_variance_le P).trans hmu.2
  have hTi:(T:ℝ)⁻¹≤1/100 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT)
  have hμgap:|μ-h|≤1/100 := by
    dsimp [μ,h]
    rw [abs_of_nonpos (sub_nonpos.mpr hmu.2)]
    linarith [hmu.1]
  have ha:∀p∈P,0≤reciprocalBernoulli p∧reciprocalBernoulli p≤1 :=
    fun p _=>reciprocalBernoulli_bounds p
  let E := fun S:Finset ℕ => |(S.card:ℝ)-h|≤3*u
  have hbad:eventProb P reciprocalBernoulli (fun S=>¬E S)≤1/4 := by
    calc
      _≤eventProb P reciprocalBernoulli (fun S=>2*u≤|bernoulliCenter P reciprocalBernoulli S|) := by
        apply eventProb_mono ha
        intro S hS hE
        change ¬ |(S.card:ℝ)-h|≤3*u at hE
        have htri:=abs_sub_le (S.card:ℝ) μ h
        change 2*u≤|(S.card:ℝ)-μ|
        linarith [lt_of_not_ge hE]
      _≤V/(2*u)^2:=eventProb_markov_center_sq P reciprocalBernoulli ha _ (by positivity)
      _≤_:=by
        apply (div_le_iff₀ (by positivity : 0<(2*u)^2)).mpr
        calc
          V≤h:=hvar
          _=(1/4:ℝ)*(2*u)^2:=by rw [mul_pow];norm_num;linarith
  have hprob: (3/4:ℝ)≤eventProb P reciprocalBernoulli E := by
    have hc:=eventProb_compl P reciprocalBernoulli E
    linarith
  let K : Finset ℕ := (range (P.card+1)).filter (fun k : ℕ =>|(k:ℝ)-h|≤3*u)
  have hK(k:ℕ)(hk:k∈K):|(k:ℝ)-h|≤3*u := (Finset.mem_filter.mp hk).2
  have hcard:=central_count_card K (show 1≤u by linarith) hK
  have hsum:(∑k∈K,pointMass P k)=eventProb P reciprocalBernoulli E := by
    rw [pointMass_sum]
    unfold eventProb
    apply sampleAvg_congr
    intro S hS
    apply congrArg eventIndicator
    apply propext
    have hs:S.card<P.card+1:=Nat.lt_succ_iff.mpr (Finset.card_le_card hS)
    change S.card∈K↔E S
    simp [K,E,hs]
  by_contra! hn
  have hbound : (∑k∈K,pointMass P k)≤(7*u)*(1/(10*u)) := by
    calc
      _≤∑k∈K,1/(10*u) :=
        Finset.sum_le_sum (fun k hk=>(hn k (hK k hk)).le)
      _=(K.card:ℝ)*(1/(10*u)):=by simp
      _≤_:=mul_le_mul_of_nonneg_right hcard (by positivity)
  have he:(7*u)*(1/(10*u))=7/10 := by field_simp [huPos.ne'] <;> ring
  rw [he,hsum] at hbound
  norm_num at hbound
  linarith

#print axioms ess_bernoulli_mean_approx
#print axioms pointMass_sum
#print axioms ess_local_seed

end ESS1967
