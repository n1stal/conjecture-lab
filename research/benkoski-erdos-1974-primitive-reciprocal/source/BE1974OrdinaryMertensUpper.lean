module
public import BE1974OrdinaryMertensBase
public import BE1974FiniteMeasure
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- Expectation of a sum in the literal finite Bernoulli product model. -/
theorem sampleAvg_sum_selected (P:Finset ℕ) (a f:ℕ→ℝ) :
    sampleAvg P a (fun S=>∑p∈S,f p)=∑p∈P,a p*f p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight]
  | insert p P hp ih =>
    rw [sampleAvg_insert hp,Finset.sum_insert hp]
    calc
      _ = sampleAvg P a (fun S=>(∑v∈S,f v)+a p*f p) := by
        apply sampleAvg_congr
        intro S hS
        have hn:p∉S:=fun h=>hp (hS h)
        rw [Finset.sum_insert hn]
        ring
      _ = _ := by rw [sampleAvg_add,ih,sampleAvg_const]; ring

noncomputable def reciprocalBernoulli (p:ℕ) : ℝ := 1/((p:ℝ)+1)

noncomputable def primeEulerProduct (P:Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)

def chosenPrimeProduct (S:Finset ℕ) : ℕ := ∏p∈S,p

theorem chosenPrimeProduct_pos {S:Finset ℕ} (hS:∀p∈S,p.Prime) :
    0<chosenPrimeProduct S := Finset.prod_pos (fun p hp=>(hS p hp).pos)

theorem chosenPrimeProduct_log {S:Finset ℕ} (hS:∀p∈S,p.Prime) :
    Real.log (chosenPrimeProduct S:ℝ)=∑p∈S,Real.log (p:ℝ) := by
  unfold chosenPrimeProduct
  rw [Nat.cast_prod,Real.log_prod (fun p hp=>by exact_mod_cast (hS p hp).ne_zero)]

theorem reciprocalBernoulli_bounds (p:ℕ) : 0≤reciprocalBernoulli p ∧ reciprocalBernoulli p≤1 := by
  unfold reciprocalBernoulli
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0<(p:ℝ)+1)).mpr
    have hp : 0≤(p:ℝ) := by positivity
    linarith

lemma reciprocalBernoulli_le_inv (p:ℕ) (hp:0<p) : reciprocalBernoulli p≤(p:ℝ)⁻¹ := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  unfold reciprocalBernoulli
  rw [←one_div]
  exact div_le_div_of_nonneg_left (by norm_num) hp' (by linarith)

/-- The probability weight times its normalizing Euler product is the
reciprocal of the actual selected product of distinct primes. -/
theorem primeEulerProduct_mul_sampleWeight {P S:Finset ℕ} (hS:S⊆P)
    (hP:∀p∈P,p.Prime) :
    primeEulerProduct P*sampleWeight P reciprocalBernoulli S=(chosenPrimeProduct S:ℝ)⁻¹ := by
  classical
  unfold primeEulerProduct sampleWeight
  rw [←Finset.prod_mul_distrib]
  calc
    _=∏p∈P, if p∈S then (p:ℝ)⁻¹ else 1 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (0:ℝ)<p:=by exact_mod_cast (hP p hp).pos
      have hpn : (p:ℝ)+1≠0 := by positivity
      unfold reciprocalBernoulli
      by_cases h : p∈S
      · simp only [h,if_true]
        field_simp [hp'.ne',hpn]
      · simp only [h,if_false]
        field_simp [hp'.ne',hpn]
        <;> ring
    _=∏p∈S,(p:ℝ)⁻¹ := by
      rw [←Finset.prod_filter]
      have he : P.filter (fun p=>p∈S)=S := by
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hS h,h⟩⟩
      rw [he]
    _=_ := by rw [chosenPrimeProduct,Nat.cast_prod,Finset.prod_inv_distrib]

/-- Elementary finite Euler product upper estimate, using only the
count of multiples and a finite Markov bound. -/
theorem primeEulerProduct_upper (X:ℕ) (hX:2≤X) :
    primeEulerProduct (allPrimeSet X)≤2+8*Real.log (X:ℝ) := by
  classical
  let P:=allPrimeSet X
  let a:=reciprocalBernoulli
  let Q:=primeEulerProduct P
  let good : Finset ℕ→Prop:=fun S=>chosenPrimeProduct S≤X^4
  have hXP : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hL : 0<Real.log (X:ℝ) := Real.log_pos hXP
  have hP : ∀p∈P,p.Prime := fun p hp=>(allPrimeSet_mem hp).1
  have ha : ∀p∈P,0≤a p ∧ a p≤1 := fun p _=>reciprocalBernoulli_bounds p
  have hQ : 0<Q := by
    dsimp [Q,primeEulerProduct]
    exact Finset.prod_pos (fun p _=>show 0<1+(p:ℝ)⁻¹ by positivity)
  have havg : sampleAvg P a (fun S=>Real.log (chosenPrimeProduct S:ℝ))≤2*Real.log (X:ℝ) := by
    calc
      _=sampleAvg P a (fun S=>∑p∈S,Real.log (p:ℝ)) :=
        sampleAvg_congr (fun S hS=>chosenPrimeProduct_log (fun p hp=>hP p (hS hp)))
      _=∑p∈P,a p*Real.log (p:ℝ) := sampleAvg_sum_selected P a _
      _≤∑p∈P,Real.log (p:ℝ)/(p:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hle := mul_le_mul_of_nonneg_right
          (reciprocalBernoulli_le_inv p (hP p hp).pos) (prime_log_nonneg (hP p hp))
        simpa only [div_eq_mul_inv,mul_comm (Real.log (p:ℝ)) ((p:ℝ)⁻¹)] using hle
      _≤_ := prime_log_mass_le X (by omega)
  have hmark : (4*Real.log (X:ℝ))*eventProb P a (fun S=>¬good S)≤2*Real.log (X:ℝ) := by
    apply le_trans _ havg
    unfold eventProb
    rw [←sampleAvg_smul]
    apply sampleAvg_mono ha
    intro S hS
    have hmpos : 0<chosenPrimeProduct S := chosenPrimeProduct_pos (fun p hp=>hP p (hS hp))
    by_cases hg:good S
    · have hh : ¬ (¬good S) := by exact not_not.mpr hg
      rw [eventIndicator_neg hh,mul_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1≤chosenPrimeProduct S by omega))
    · rw [eventIndicator_pos hg,mul_one]
      have hle : X^4≤chosenPrimeProduct S := by dsimp [good] at hg; omega
      have hleR : ((X:ℝ)^4)≤(chosenPrimeProduct S:ℝ) := by exact_mod_cast hle
      have h := Real.log_le_log (by positivity : 0<(X:ℝ)^4) hleR
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hbad : eventProb P a (fun S=>¬good S)≤1/2 := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0<4*Real.log (X:ℝ) by positivity)
    nlinarith only [hmark,hh]
  have hgood : 1/2≤eventProb P a good := by
    have hh := eventProb_compl P a good
    linarith
  let G:=P.powerset.filter good
  have hmass : Q*eventProb P a good = ∑S∈G,(chosenPrimeProduct S:ℝ)⁻¹ := by
    unfold eventProb sampleAvg
    change Q*(∑S∈P.powerset,sampleWeight P a S*eventIndicator (good S))=
      ∑S∈P.powerset.filter good,(chosenPrimeProduct S:ℝ)⁻¹
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hS
    rw [←mul_assoc,show Q*sampleWeight P a S=(chosenPrimeProduct S:ℝ)⁻¹ from
      primeEulerProduct_mul_sampleWeight (Finset.mem_powerset.mp hS) hP]
    by_cases h:good S
    · rw [eventIndicator_pos h,mul_one,if_pos h]
    · rw [eventIndicator_neg h,mul_zero,if_neg h]
  have hinj : Set.InjOn chosenPrimeProduct ↑G := by
    intro S hS T hT he
    have hs : S⊆P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have ht : T⊆P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hSf : (chosenPrimeProduct S).primeFactors=S :=
      Nat.primeFactors_prod (fun p hp=>hP p (hs hp))
    have hTf : (chosenPrimeProduct T).primeFactors=T :=
      Nat.primeFactors_prod (fun p hp=>hP p (ht hp))
    rw [he] at hSf
    exact hSf.symm.trans hTf
  have hsub : G.image chosenPrimeProduct ⊆ Icc 1 (X^4) := by
    intro m hm
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hm
    have hs : S⊆P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    exact Finset.mem_Icc.mpr ⟨by have := chosenPrimeProduct_pos (fun p hp=>hP p (hs hp)); omega,
      (Finset.mem_filter.mp hS).2⟩
  have hharm : (∑m∈Icc 1 (X^4),(m:ℝ)⁻¹)≤1+4*Real.log (X:ℝ) := by
    have h:=harmonic_le_one_add_log (X^4)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  have htotal : Q/2≤1+4*Real.log (X:ℝ) := by
    calc
      _=Q*(1/2) := by ring
      _≤Q*eventProb P a good := mul_le_mul_of_nonneg_left hgood hQ.le
      _=∑S∈G,(chosenPrimeProduct S:ℝ)⁻¹ := hmass
      _=∑m∈G.image chosenPrimeProduct,(m:ℝ)⁻¹ := by
        rw [Finset.sum_image hinj]
      _≤∑m∈Icc 1 (X^4),(m:ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
      _≤_ := hharm
  change Q≤2+8*Real.log (X:ℝ)
  linarith

/-- A two-sided prime reciprocal estimate with an absolute additive
constant. No asymptotic prime-counting input is invoked. -/
theorem full_prime_reciprocal_upper (X:ℕ) (hX:2≤X) :
    (∑p∈allPrimeSet X,(p:ℝ)⁻¹)≤Real.log (Real.log (X:ℝ))+5 := by
  classical
  let P:=allPrimeSet X
  let Q:=primeEulerProduct P
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hlog : Real.log 2≤Real.log (X:ℝ) := Real.log_le_log (by norm_num) hX2
  have hl2 : (0.69:ℝ)<Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2u : Real.log 2<0.7 := by linarith [Real.log_two_lt_d9]
  have hl : 0<Real.log (X:ℝ) := by linarith
  have hP : ∀p∈P,p.Prime := fun p hp=>(allPrimeSet_mem hp).1
  have hQ : 0<Q := by
    dsimp [Q,primeEulerProduct]
    exact Finset.prod_pos (fun p _=>show 0<1+(p:ℝ)⁻¹ by positivity)
  have hsum : (∑p∈P,(p:ℝ)⁻¹)≤(∑p∈P,Real.log (1+(p:ℝ)⁻¹))+∑p∈P,((p:ℝ)^2)⁻¹ := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp' : (0:ℝ)<p := by exact_mod_cast (hP p hp).pos
    have h := Real.one_sub_inv_le_log_of_pos (show 0<1+(p:ℝ)⁻¹ by positivity)
    have haux : (p:ℝ)⁻¹-((p:ℝ)^2)⁻¹≤1-(1+(p:ℝ)⁻¹)⁻¹ := by
      field_simp [hp'.ne',show (p:ℝ)+1≠0 by positivity]
      <;> nlinarith
    linarith
  have hsub : P⊆Icc 1 X := fun p hp=>(Finset.mem_filter.mp hp).1
  have hsquare : (∑p∈P,((p:ℝ)^2)⁻¹)≤2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)).trans
      (square_inverse_sum_le_two X)
  have he : Real.log Q=∑p∈P,Real.log (1+(p:ℝ)⁻¹) := by
    dsimp [Q,primeEulerProduct]
    exact Real.log_prod (fun p _=>by positivity)
  have hQbound : Q≤16*Real.log (X:ℝ) := by
    have h:=primeEulerProduct_upper X hX
    change Q≤2+8*Real.log (X:ℝ) at h
    linarith
  have hlogQ : Real.log Q≤4*Real.log 2+Real.log (Real.log (X:ℝ)) := by
    calc
      _≤Real.log (16*Real.log (X:ℝ)) := Real.log_le_log hQ hQbound
      _=_ := by
        rw [Real.log_mul (by norm_num) hl.ne',show (16:ℝ)=2^4 by norm_num,Real.log_pow]
        norm_num
  change (∑p∈P,(p:ℝ)⁻¹)≤Real.log (Real.log (X:ℝ))+5
  linarith

end BenkoskiErdos1974
