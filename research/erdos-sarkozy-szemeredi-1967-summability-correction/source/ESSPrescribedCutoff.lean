module
public import ESSPrimeCutoffsNormalize
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

def prescribedL (x : ℝ) : ℝ := Real.log (Real.log x)
def prescribedCenter (T : ℕ) : ℝ := Real.log (Real.log (T:ℝ)) + Real.log 21

/-- The finite sum over the actual natural numbers strictly below a real
cutoff. Membership in range ceil(x) is equivalent to the real inequality a<x. -/
def reciprocalBelowReal (A : Set ℕ) (x : ℝ) : ℝ :=
  reciprocalBelow A ⌈x⌉₊

def normalizedBelowReal (A : Set ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (prescribedL x) / Real.log x * reciprocalBelowReal A x

lemma prescribedL_strict {x y : ℝ} (hx:1<x) (hxy:x<y) :
    prescribedL x < prescribedL y := by
  unfold prescribedL
  exact Real.log_lt_log (Real.log_pos hx) (Real.log_lt_log (by linarith) hxy)

lemma prescribedL_mono {x y : ℝ} (hx:1<x) (hxy:x≤y) :
    prescribedL x ≤ prescribedL y := by
  rcases lt_or_eq_of_le hxy with h|h
  · exact (prescribedL_strict hx h).le
  · subst y; rfl

lemma prescribed_reciprocal_nonneg (A:Set ℕ) (x:ℝ) :
    0≤reciprocalBelowReal A x := by
  unfold reciprocalBelowReal reciprocalBelow
  exact Finset.sum_nonneg (fun _ _=>by positivity)

lemma prescribed_normalized_nonneg {x:ℝ} (hx:1<x) (A:Set ℕ) :
    0≤normalizedBelowReal A x := by
  unfold normalizedBelowReal
  exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.log_pos hx).le)
    (prescribed_reciprocal_nonneg A x)

lemma prescribed_reciprocal_mono {A B:Set ℕ} (hAB:A⊆B) (x:ℝ) :
    reciprocalBelowReal A x≤reciprocalBelowReal B x := by
  unfold reciprocalBelowReal reciprocalBelow
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hAB (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _=>by positivity)

lemma prescribed_normalized_mono {A B:Set ℕ} {x:ℝ} (hx:1<x) (hAB:A⊆B) :
    normalizedBelowReal A x≤normalizedBelowReal B x := by
  unfold normalizedBelowReal
  exact mul_le_mul_of_nonneg_left (prescribed_reciprocal_mono hAB x)
    (div_nonneg (Real.sqrt_nonneg _) (Real.log_pos hx).le)

lemma prescribed_reciprocal_sum_le {A:Set ℕ} {x:ℝ} {F:Finset ℕ}
    (hF:∀a∈F,a∈A ∧ (a:ℝ)<x) :
    (∑a∈F,(a:ℝ)⁻¹)≤reciprocalBelowReal A x := by
  unfold reciprocalBelowReal reciprocalBelow
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hA,hx⟩:=hF a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hx),hA⟩
  · intro a _ _
    positivity

/-- The elementary finite Mertens envelope for an arbitrary integer
harmonic target, not just the equally spaced original construction. -/
lemma prescribed_harmonic_envelope {T t y:ℕ} (hT:100≤T) (hy:T<y)
    (hlo:(t:ℝ)≤harmMass (primeWindow T y))
    (hhi:harmMass (primeWindow T y)≤(t:ℝ)+1/(T:ℝ)) :
    |prescribedL (((y^21):ℕ):ℝ)-(t:ℝ)-prescribedCenter T|≤7 := by
  have hTa:2≤T:=by omega
  have hy2:2≤y:=hTa.trans hy.le
  have hsplit:=primeWindow_mass_split hy.le
  have h1:=harmonic_full_lower T hTa
  have h2:=harmonic_full_lower y hy2
  have h3:=full_prime_reciprocal_upper T hTa
  have h4:=full_prime_reciprocal_upper y hy2
  change harmMass (allPrimeSet T)≤Real.log (Real.log (T:ℝ))+5 at h3
  change harmMass (allPrimeSet y)≤Real.log (Real.log (y:ℝ))+5 at h4
  have hlog2:Real.log 2<1:=by linarith only [Real.log_two_lt_d9]
  have hTR:(1:ℝ)≤T:=by exact_mod_cast (show 1≤T by omega)
  have hdiv:1/(T:ℝ)≤1:=(div_le_one (by linarith : (0:ℝ)<T)).2 hTR
  have hylog:0<Real.log (y:ℝ):=
    Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hEq : prescribedL (((y^21):ℕ):ℝ) =
      Real.log 21+Real.log (Real.log (y:ℝ)) := by
    unfold prescribedL
    rw [Nat.cast_pow,Real.log_pow]
    change Real.log ((21:ℝ)*Real.log (y:ℝ))=_
    rw [Real.log_mul (by norm_num) hylog.ne']
  rw [hEq,prescribedCenter,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,hsplit,hlo,hhi,hlog2,hdiv]

structure PrescribedCutoffData (T:ℕ) (x:ℝ) where
  t : ℕ
  y : ℕ
  above : T<y
  target_pos : 0<t
  target_lower : (t:ℝ)≤prescribedL x-prescribedCenter T-8
  target_upper : prescribedL x-prescribedCenter T-8<(t:ℝ)+1
  mass_lower : (t:ℝ)≤harmMass (primeWindow T y)
  mass_upper : harmMass (primeWindow T y)≤(t:ℝ)+1/(T:ℝ)
  below : (((y^21):ℕ):ℝ)<x
  y_eq : y=leastHarmonicCutoff T t
  log_lower : prescribedL x-16≤prescribedL (((y^21):ℕ):ℝ)
  log_upper : prescribedL (((y^21):ℕ):ℝ)≤prescribedL x-1

/-- Choose the integer harmonic target by flooring the desired real
log-log cutoff minus a fixed absolute margin. -/
theorem prescribed_cutoff_exists {T:ℕ} {x:ℝ}
    (hT:100≤T) (hx:1<x)
    (hlarge:prescribedCenter T+10≤prescribedL x) :
    Nonempty (PrescribedCutoffData T x) := by
  let a:=prescribedL x-prescribedCenter T-8
  have ha:2≤a:=by dsimp [a];linarith
  let t:=⌊a⌋₊
  have ht2:2≤t:=by
    change 2≤⌊a⌋₊
    exact Nat.le_floor (show (2:ℝ)≤a from ha)
  have ht:0<t:=by omega
  have htlo:(t:ℝ)≤a:=Nat.floor_le (by linarith)
  have hthi:a<(t:ℝ)+1:=Nat.lt_floor_add_one a
  let y:=leastHarmonicCutoff T t
  have hy:T<y:=leastHarmonicCutoff_above ht
  have hm:=leastHarmonicCutoff_mass (show 0<T by omega) ht
  have henv:=prescribed_harmonic_envelope hT hy hm.1 hm.2
  obtain ⟨he1,he2⟩:=abs_le.mp henv
  have hlo:prescribedL x-16≤prescribedL (((y^21):ℕ):ℝ):=by
    dsimp [a] at hthi
    linarith only [he1,hthi]
  have hhi:prescribedL (((y^21):ℕ):ℝ)≤prescribedL x-1:=by
    dsimp [a] at htlo
    linarith only [he2,htlo]
  have hbelow:(((y^21):ℕ):ℝ)<x:=by
    by_contra! h
    have hh:=prescribedL_mono hx h
    linarith only [hh,hhi]
  exact ⟨⟨t,y,hy,ht,htlo,hthi,hm.1,hm.2,hbelow,rfl,hlo,hhi⟩⟩

theorem prescribed_cutoff_y_mono {T:ℕ} {x x':ℝ}
    (D:PrescribedCutoffData T x) (D':PrescribedCutoffData T x')
    (ht:D.t≤D'.t) : D.y≤D'.y := by
  rw [D.y_eq,D'.y_eq]
  unfold leastHarmonicCutoff
  apply Nat.find_min'
  have h:(D.t:ℝ)≤(D'.t:ℝ):=by exact_mod_cast ht
  exact h.trans (leastHarmonicCutoff_lower T D'.t)

theorem prescribed_cutoff_y_strict {T:ℕ} {x x':ℝ} (hT:100≤T)
    (D:PrescribedCutoffData T x) (D':PrescribedCutoffData T x')
    (ht:D.t<D'.t) : D.y<D'.y := by
  by_contra! h
  have hmono:=essWindow_mass_mono (T:=T) h
  have hgap:(D.t:ℝ)+1≤(D'.t:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt ht)
  have hdiv:1/(T:ℝ)<1:=(div_lt_one (by exact_mod_cast (show 0<T by omega) : (0:ℝ)<T)).2
    (by exact_mod_cast (show 1<T by omega))
  linarith only [hmono,D.mass_upper,D'.mass_lower,hgap,hdiv]

lemma prescribed_target_difference {T:ℕ} {x x':ℝ}
    (D:PrescribedCutoffData T x) (D':PrescribedCutoffData T x') :
    |(D'.t:ℝ)-(D.t:ℝ)-(prescribedL x'-prescribedL x)|≤1 := by
  rw [abs_le]
  constructor <;> linarith only [D.target_lower,D.target_upper,D'.target_lower,D'.target_upper]

lemma prescribed_log_comparison {T:ℕ} {x:ℝ}
    (D:PrescribedCutoffData T x) (hT:100≤T) (hx:1<x) :
    Real.log x≤21*Real.exp 16*Real.log (D.y:ℝ) := by
  have hy:1<D.y:=by have:=D.above;omega
  have hylog:0<Real.log (D.y:ℝ):=Real.log_pos (by exact_mod_cast hy)
  have hp:0<Real.log (((D.y^21):ℕ):ℝ):=by
    rw [Nat.cast_pow,Real.log_pow]
    change 0<(21:ℝ)*Real.log (D.y:ℝ)
    positivity
  have hh:prescribedL x≤prescribedL (((D.y^21):ℕ):ℝ)+16:=by linarith [D.log_lower]
  have he:=Real.exp_le_exp.mpr hh
  unfold prescribedL at he
  rw [Real.exp_add,Real.exp_log (Real.log_pos hx),Real.exp_log hp,Nat.cast_pow,Real.log_pow] at he
  have he':Real.log x≤(21:ℝ)*Real.log (D.y:ℝ)*Real.exp 16:=he
  calc
    _≤21*Real.log (D.y:ℝ)*Real.exp 16:=he'
    _=_:=by ring

theorem prescribed_normalization_lower {T:ℕ} {x:ℝ}
    (D:PrescribedCutoffData T x) (hT:100≤T) (hx:1<x)
    {H P R:ℝ} (hH:0≤H) (hHL:H≤prescribedL x) (hP:0≤P)
    (hR:primeEulerProduct (primeWindow T D.y)*P≤R) :
    Real.sqrt H/(21*Real.exp 16*(4+16*Real.log (T:ℝ)))*P≤
      Real.sqrt (prescribedL x)/Real.log x*R := by
  let K:ℝ:=4+16*Real.log (T:ℝ)
  let Z:ℝ:=primeEulerProduct (primeWindow T D.y)
  have hK:0<K:=by
    have h:=Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast (show 1≤T by omega))
    dsimp [K];linarith
  have hL:0<Real.log x:=Real.log_pos hx
  have hZ0:0≤Z:=essEuler_nonneg _
  have hm:=essEuler_lower hT D.above.le
  change Real.log (D.y:ℝ)≤K*Z at hm
  have hlog:=prescribed_log_comparison D hT hx
  have hmul:=mul_le_mul_of_nonneg_left hm (show 0≤21*Real.exp 16 by positivity)
  have hh:Real.log x≤(21*Real.exp 16*K)*Z:=by
    calc
      _≤21*Real.exp 16*Real.log (D.y:ℝ):=hlog
      _≤21*Real.exp 16*(K*Z):=hmul
      _= _:=by ring
  have hDen:0<21*Real.exp 16*K:=by positivity
  have hratio:1/(21*Real.exp 16*K)≤Z/Real.log x:=by
    apply (div_le_div_iff₀ hDen hL).2
    simpa only [one_mul,mul_comm] using hh
  have hs:=Real.sqrt_le_sqrt hHL
  have h1:=mul_le_mul hs hratio (show 0≤1/(21*Real.exp 16*K) by positivity) (Real.sqrt_nonneg _)
  have h2:=mul_le_mul_of_nonneg_right h1 hP
  have h3:=mul_le_mul_of_nonneg_left hR
    (div_nonneg (Real.sqrt_nonneg (prescribedL x)) hL.le)
  change Real.sqrt H/(21*Real.exp 16*K)*P≤_
  calc
    _=(Real.sqrt H*(1/(21*Real.exp 16*K)))*P:=by ring
    _≤(Real.sqrt (prescribedL x)*(Z/Real.log x))*P:=h2
    _=Real.sqrt (prescribedL x)/Real.log x*(Z*P):=by ring
    _≤_:=h3

theorem prescribed_normalized_good_lower {T:ℕ} {x:ℝ}
    (D:PrescribedCutoffData T x) (hT:100≤T) (hx:1<x)
    {H P:ℝ} (hH:0≤H) (hHL:H≤prescribedL x) (hP:0≤P)
    {A:Set ℕ} {F:Finset ℕ}
    (hF:∀a∈F,a∈A ∧ a≤D.y^20)
    (hR:primeEulerProduct (primeWindow T D.y)*P≤∑a∈F,(a:ℝ)⁻¹) :
    Real.sqrt H/(21*Real.exp 16*(4+16*Real.log (T:ℝ)))*P≤
      normalizedBelowReal A x := by
  have hy:1<D.y:=by have:=D.above;omega
  have hp:D.y^20<D.y^21:=Nat.pow_lt_pow_right hy (by norm_num)
  have hpR:(D.y^20:ℕ) < (D.y^21:ℕ):=hp
  have hF' (a:ℕ) (ha:a∈F):a∈A ∧ (a:ℝ)<x:=by
    obtain ⟨hA,h⟩:=hF a ha
    have hly:a<D.y^21:=h.trans_lt hpR
    exact ⟨hA,(show (a:ℝ)<(((D.y^21):ℕ):ℝ) by exact_mod_cast hly).trans D.below⟩
  have hsum:=prescribed_reciprocal_sum_le hF'
  exact prescribed_normalization_lower D hT hx hH hHL hP (hR.trans hsum)

end
end ESS1967
