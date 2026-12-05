module
public import BE1974OrdinaryBase
public import BE1974OrdinaryMertensUpper
public import BE1974PrimeHarmonic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 500000

lemma primeWindow_mass_split {a b:ℕ} (hab:a≤b) :
    harmMass (allPrimeSet a)+harmMass (primeWindow a b)=harmMass (allPrimeSet b) := by
  classical
  have hd : Disjoint (allPrimeSet a) (primeWindow a b) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hpa := (allPrimeSet_mem hp).2
    have hqa := (primeWindow_members hq).1
    omega
  have he : allPrimeSet a ∪ primeWindow a b=allPrimeSet b := by
    ext p
    simp only [allPrimeSet,primeWindow,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro (h|h)
      · exact ⟨⟨h.1.1,h.1.2.trans hab⟩,h.2⟩
      · exact ⟨⟨by omega,h.1.2⟩,h.2⟩
    · intro h
      by_cases hp:p≤a
      · exact Or.inl ⟨⟨h.1.1,hp⟩,h.2⟩
      · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩
  unfold harmMass
  rw [←he,Finset.sum_union hd]

theorem harmMass_nonneg (P:Finset ℕ) : 0≤harmMass P := by
  unfold harmMass
  exact Finset.sum_nonneg (fun p _=>by positivity)

lemma harmonic_full_lower (x:ℕ) (hx:2≤x) :
    Real.log (Real.log (x:ℝ))≤Real.log 2+harmMass (allPrimeSet x) := by
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hl : 0<Real.log (x:ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (x:ℝ)≤Real.log ((x:ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  exact (Real.log_le_log hl h1).trans (full_prime_reciprocal_lower x hx)

lemma ordinaryLower_two (t:ℕ) : 2≤ordinaryLower t := by
  unfold ordinaryLower
  exact le_self_pow₀ (by norm_num) (by positivity : 2^(900*t)≠(0:ℕ))

lemma ordinaryUpper_two (t:ℕ) : 2≤ordinaryUpper t :=
  (ordinaryLower_two t).trans (ordinaryLower_le_upper t)

lemma ordinaryLower_loglog (t:ℕ) :
    Real.log (Real.log (ordinaryLower t:ℝ)) = ((900*t:ℕ):ℝ)*Real.log 2+Real.log (Real.log 2) := by
  unfold ordinaryLower
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [Real.log_mul (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.log_pow]

lemma ordinaryUpper_loglog (t:ℕ) :
    Real.log (Real.log (ordinaryUpper t:ℝ)) = ((1000*t:ℕ):ℝ)*Real.log 2+Real.log (Real.log 2) := by
  unfold ordinaryUpper
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [Real.log_mul (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.log_pow]

/-- Absolute pool mass bounds at the explicitly chosen finite horizons. -/
theorem ordinary_pool_bounds (T:ℕ) : ∃t0:ℕ,∀t≥t0,
    1≤t ∧ T<ordinaryLower t ∧ ((622*t:ℕ):ℝ)≤harmMass (earlyPool T t) ∧
    ((69*t:ℕ):ℝ)≤harmMass (latePool t) ∧
    harmMass (earlyPool T t)+harmMass (latePool t)≤((695*t:ℕ):ℝ) := by
  let a:=harmMass (allPrimeSet T)
  let b:=Real.log (Real.log 2)
  let C:=a+|b|+Real.log 2+10
  have ha : 0≤a := harmMass_nonneg _
  have hb1 : -|b|≤b := neg_abs_le _
  have hb2 : b≤|b| := le_abs_self _
  have hb0 : 0≤|b| := abs_nonneg _
  have hlogL : (0.693:ℝ)<Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogU : Real.log 2<(0.694:ℝ) := by linarith only [Real.log_two_lt_d9]
  have hC : 0≤C := by dsimp [C]; linarith only [ha,hb0,hlogL]
  obtain ⟨t0,ht0⟩:=exists_nat_gt (10*C+(T:ℝ)+2)
  refine ⟨t0,?_⟩
  intro t ht
  have htr : 10*C+(T:ℝ)+2<(t:ℝ) := ht0.trans_le (by exact_mod_cast ht)
  have hTR : 0≤(T:ℝ) := by positivity
  have htR : 0≤(t:ℝ) := by positivity
  have ht1 : 1≤t := by
    have hh : (1:ℝ)≤t := by linarith only [hC,htr,hTR]
    exact_mod_cast hh
  have hTt : T<t := by
    have hh : (T:ℝ)<t := by linarith only [hC,htr]
    exact_mod_cast hh
  have hZ : T<ordinaryLower t := hTt.trans_le (ordinaryLower_ge t)
  have hCsmall : C<(t:ℝ)/10 := by linarith only [htr,hTR]
  have hmulL:=mul_le_mul_of_nonneg_right hlogL.le htR
  have hmulU:=mul_le_mul_of_nonneg_right hlogU.le htR
  let z:=ordinaryLower t
  let y:=ordinaryUpper t
  have hz2 : 2≤z := ordinaryLower_two t
  have hy2 : 2≤y := ordinaryUpper_two t
  have hzy : z≤y := ordinaryLower_le_upper t
  have haz := primeWindow_mass_split hZ.le
  have hzy' := primeWindow_mass_split hzy
  change a+harmMass (earlyPool T t)=harmMass (allPrimeSet z) at haz
  change harmMass (allPrimeSet z)+harmMass (latePool t)=harmMass (allPrimeSet y) at hzy'
  have hZlow:=harmonic_full_lower z hz2
  have hZhigh:=full_prime_reciprocal_upper z hz2
  have hYlow:=harmonic_full_lower y hy2
  have hYhigh:=full_prime_reciprocal_upper y hy2
  change harmMass (allPrimeSet z)≤Real.log (Real.log (z:ℝ))+5 at hZhigh
  change harmMass (allPrimeSet y)≤Real.log (Real.log (y:ℝ))+5 at hYhigh
  have hZlog : Real.log (Real.log (z:ℝ))=((900*t:ℕ):ℝ)*Real.log 2+b := ordinaryLower_loglog t
  have hYlog : Real.log (Real.log (y:ℝ))=((1000*t:ℕ):ℝ)*Real.log 2+b := ordinaryUpper_loglog t
  have hzL : (623.7:ℝ)*(t:ℝ)+b≤Real.log (Real.log (z:ℝ)) := by
    rw [hZlog]
    push_cast
    nlinarith only [hmulL]
  have hyU : Real.log (Real.log (y:ℝ))≤(694:ℝ)*(t:ℝ)+b := by
    rw [hYlog]
    push_cast
    nlinarith only [hmulU]
  have hD : (69.3:ℝ)*(t:ℝ)≤Real.log (Real.log (y:ℝ))-Real.log (Real.log (z:ℝ)) := by
    rw [hYlog,hZlog]
    push_cast
    nlinarith only [hmulL]
  have hC1 : a+Real.log 2-b≤C := by dsimp [C]; linarith only [hb1]
  have hC2 : Real.log 2+5≤C := by dsimp [C]; linarith only [ha,hb0]
  have hC3 : b+5≤C := by dsimp [C]; linarith only [ha,hb2,hlogL]
  refine ⟨ht1,hZ,?_,?_,?_⟩
  · push_cast
    linarith only [hC1,hCsmall,hZlow,hzL,haz,htR]
  · push_cast
    linarith only [hC2,hCsmall,hD,hYlow,hZhigh,hzy',htR]
  · push_cast
    linarith only [hC3,hCsmall,hYhigh,hyU,haz,hzy',ha,htR]

end BenkoskiErdos1974
