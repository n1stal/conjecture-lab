module
public import ESSProductCutoffConditional

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 600000

/-- Exact expected log product on any event, expressed as weighted inclusion
probabilities of the actual selected primes. -/
theorem ess_log_expect_identity {P:Finset ℕ} (hP:∀p∈P,p.Prime) (E:Finset ℕ→Prop) :
    sampleAvg P reciprocalBernoulli
      (fun S=>eventIndicator (E S)*Real.log (chosenPrimeProduct S:ℝ)) =
        ∑p∈P,Real.log (p:ℝ)*eventProb P reciprocalBernoulli (fun S=>E S∧p∈S) := by
  classical
  calc
    _=sampleAvg P reciprocalBernoulli
        (fun S=>∑p∈P,Real.log (p:ℝ)*eventIndicator (E S∧p∈S)) := by
      apply sampleAvg_congr
      intro S hS
      rw [chosenPrimeProduct_log (fun p hp=>hP p (hS hp))]
      by_cases he:E S
      · rw [eventIndicator_pos he,one_mul]
        have hf : P.filter (fun p=>p∈S)=S := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun h=>h.2,fun h=>⟨hS h,h⟩⟩
        calc
          _ = ∑ p∈P.filter (fun p=>p∈S),Real.log (p:ℝ) := by rw [hf]
          _ = ∑ p∈P, if p∈S then Real.log (p:ℝ) else 0 := by rw [Finset.sum_filter]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro p _
            by_cases hp:p∈S <;> simp [he,hp]
      · simp [he]
    _=_ := by
      unfold eventProb sampleAvg
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro S hS
      ring

/-- A bounded conditional prime-inclusion probability controls the
conditional logarithm of the actual product and hence gives Markov retention. -/
theorem ess_log_good_lower {P:Finset ℕ} {Y:ℕ}
    (hY:1<Y) (hP:∀p∈P,p.Prime∧p≤Y) (E:Finset ℕ→Prop)
    (hInc:∀p∈P,eventProb P reciprocalBernoulli (fun S=>E S∧p∈S)≤
      (3/(p:ℝ))*eventProb P reciprocalBernoulli E) :
    eventProb P reciprocalBernoulli E / 2 ≤
      eventProb P reciprocalBernoulli (fun S=>E S∧chosenPrimeProduct S≤Y^20) := by
  let L:=Real.log (Y:ℝ)
  have hL:0<L:=Real.log_pos (by exact_mod_cast hY)
  have ha:∀p∈P,0≤reciprocalBernoulli p∧reciprocalBernoulli p≤1 :=
    fun p _=>reciprocalBernoulli_bounds p
  have hPr:∀p∈P,p.Prime:= fun p hp=>(hP p hp).1
  have hEP:0≤eventProb P reciprocalBernoulli E:=eventProb_nonneg ha _
  let e:=eventProb P reciprocalBernoulli E
  let z:=sampleAvg P reciprocalBernoulli
      (fun S=>eventIndicator (E S)*Real.log (chosenPrimeProduct S:ℝ))
  have hz:z≤6*L*e := by
    dsimp [z]
    rw [ess_log_expect_identity hPr]
    calc
      _≤∑p∈P,Real.log (p:ℝ)*((3/(p:ℝ))*e) :=
        Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hInc p hp) (prime_log_nonneg (hPr p hp)))
      _ = 3*e*(∑p∈P,Real.log (p:ℝ)/(p:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _≤3*e*(2*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : P⊆allPrimeSet Y := by
          intro p hp
          unfold allPrimeSet
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hP p hp).1.pos,(hP p hp).2⟩,
            (hP p hp).1⟩
        have hh : (∑p∈P,Real.log (p:ℝ)/(p:ℝ))≤
            ∑p∈allPrimeSet Y,Real.log (p:ℝ)/(p:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun p hp _=>div_nonneg (prime_log_nonneg (allPrimeSet_mem hp).1) (by positivity))
        exact hh.trans (prime_log_mass_le Y (by omega))
      _=_ := by ring
  let bad:=fun S:Finset ℕ=>E S∧¬chosenPrimeProduct S≤Y^20
  have hm : 20*L*eventProb P reciprocalBernoulli bad≤z := by
    unfold eventProb
    rw [←sampleAvg_smul]
    apply sampleAvg_mono ha
    intro S hS
    have hs:0<chosenPrimeProduct S:=chosenPrimeProduct_pos (fun p hp=>hPr p (hS hp))
    have hlog:0≤Real.log (chosenPrimeProduct S:ℝ):=Real.log_nonneg (by exact_mod_cast hs)
    by_cases he:E S
    · by_cases hg:chosenPrimeProduct S≤Y^20
      · have hn:¬bad S:=fun h=>h.2 hg
        simp only [eventIndicator_neg hn,eventIndicator_pos he,mul_zero,one_mul]
        exact hlog
      · have hb:bad S:=⟨he,hg⟩
        simp only [eventIndicator_pos he,eventIndicator_pos hb,mul_one,one_mul]
        have hpow:(Y:ℝ)^20≤(chosenPrimeProduct S:ℝ) := by exact_mod_cast (le_of_not_ge hg)
        have hlt:=Real.log_le_log (show 0<(Y:ℝ)^20 by positivity) hpow
        rw [Real.log_pow] at hlt
        norm_num at hlt
        exact hlt
    · have hn:¬bad S:=fun h=>he h.1
      simp only [eventIndicator_neg he,eventIndicator_neg hn,mul_zero,zero_mul,le_refl]
  have hsum :
      eventProb P reciprocalBernoulli (fun S=>E S∧chosenPrimeProduct S≤Y^20) +
        eventProb P reciprocalBernoulli bad=e := by
    dsimp [e]
    unfold eventProb
    rw [←sampleAvg_add]
    apply sampleAvg_congr
    intro S _
    dsimp [bad]
    by_cases he:E S <;> by_cases hg:chosenPrimeProduct S≤Y^20 <;> simp [he,hg]
  have hbnd : 20*eventProb P reciprocalBernoulli bad≤6*e := by
    have h:=hm.trans hz
    apply le_of_mul_le_mul_left _ hL
    calc
      _ = 20*L*eventProb P reciprocalBernoulli bad := by ring
      _ ≤ 6*L*e := h
      _ = _ := by ring
  change e/2≤_
  linarith

#print axioms ess_log_expect_identity
#print axioms ess_log_good_lower

end ESS1967
