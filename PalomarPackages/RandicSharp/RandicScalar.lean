module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace AkbariRandic
private theorem scalar_aux (k m R t : ℝ) (hk:0<k) (hkm:k≤m)
    (ht:0≤t) (hb:k^2≥t*k+8*t^3/27)
    (hs:R≥k^2/m+(Real.sqrt (m-k))^3/(Real.sqrt 2*m)) : t≤R := by
  let a := Real.sqrt 2
  let x := Real.sqrt (m-k)
  have ha : 0<a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a^2=2 := Real.sq_sqrt (by norm_num)
  have hx : 0≤x := Real.sqrt_nonneg _
  have hx2 : x^2=m-k := Real.sq_sqrt (sub_nonneg.mpr hkm)
  have hm : 0<m := lt_of_lt_of_le hk hkm
  have hpol : 0≤(x-2*a*t/3)^2*(x+a*t/3) := mul_nonneg (sq_nonneg _) (by positivity)
  have htpoly : 0≤x^3-a*t*x^2+8*a*t^3/27 := by
    calc
      0 ≤ (x-2*a*t/3)^2*(x+a*t/3) := hpol
      _ = _ := by linear_combination (a*t^3*4/27)*(ha2)

  have hdiv : t*x^2-8*t^3/27 ≤ x^3/a := (le_div_iff₀ ha).2 (by linarith)
  have haux : t*m ≤ k^2+x^3/a := by rw [hx2] at hdiv; linarith
  have h1 : t ≤ (k^2+x^3/a)/m := (le_div_iff₀ hm).2 haux
  apply le_trans h1
  convert hs using 1
  change (k^2+x^3/a)/m = k^2/m + x^3/(a*m)
  ring
private theorem rpow_to_nat (x r : ℝ) (n:ℕ) (hx:0≤x) :
    (x^r)^n = x^(r*(n:ℝ)) := by
  rw [Real.rpow_mul hx,Real.rpow_natCast]
private theorem cbrt_pow (x:ℝ) (hx:0≤x) :
    (x^(2/3:ℝ))^3=x^2 := by
  rw [rpow_to_nat _ _ _ hx]
  norm_num

theorem scalar_nearperfect (k m:ℕ) (R:ℝ) (hk:0<k) (hkm:k≤m)
    (hs : R ≥ (k:ℝ)^2/m + (Real.sqrt ((m:ℝ)-k))^3/(Real.sqrt 2*m)) :
    (3/2:ℝ)*(k:ℝ)^(2/3:ℝ)-Real.sqrt ((k:ℝ)/2) ≤ R := by
  let K : ℝ := k
  let a : ℝ := Real.sqrt 2
  let u : ℝ := K^(1/6:ℝ)
  have hK : 0<K := by dsimp [K]; exact_mod_cast hk
  have h1 : 1≤K := by dsimp [K]; exact_mod_cast (show 1≤k by omega)
  have hu : 1≤u := Real.one_le_rpow h1 (by norm_num)
  have ha : 0<a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a^2=2 := Real.sq_sqrt (by norm_num)
  have haLo : 141/100≤a := by nlinarith
  have haHi : a≤142/100 := by nlinarith
  have hu6 : u^6=K := by
    rw [show u=K^(1/6:ℝ) by rfl,rpow_to_nat _ _ _ (le_of_lt hK)]
    norm_num
  have hu4 : u^4=K^(2/3:ℝ) := by
    rw [show u=K^(1/6:ℝ) by rfl,rpow_to_nat _ _ _ (le_of_lt hK)]
    congr 1
    norm_num
  have hsqrt : Real.sqrt (K/2)=u^3/a := by
    have hnon : 0≤u^3/a := by positivity
    have hsq : (u^3/a)^2=K/2 := by
      rw [div_pow,← pow_mul,ha2]
      norm_num
      rw [hu6]
    rw [← hsq,Real.sqrt_sq hnon]
  rw [show (k:ℝ)=K by rfl,←hu4,hsqrt]
  have hfrac : 1/a=a/2 := by
    apply (div_eq_iff (ne_of_gt ha)).2
    nlinarith
  have ht : 0≤(3/2:ℝ)*u^4-u^3/a := by
    rw [show u^3/a=u^3*(a/2) by rw [← hfrac]; ring]
    have : 0≤u^3*((3/2)*u-a/2) := mul_nonneg (by positivity) (by linarith)
    linarith only [this]
  apply scalar_aux K (m:ℝ) R _ hK (by dsimp [K]; exact_mod_cast hkm) ht _ hs
  have hquad : 0≤ a*u^2-(13/6)*u+a/2+2*a/27 := by
    have hprod : 0≤(u-1)*(a*(u+1)-13/6) := by
      apply mul_nonneg (by linarith)
      have : 2*a ≤ a*(u+1) := by nlinarith [mul_nonneg (le_of_lt ha) (show 0≤u-1 by linarith)]
      linarith
    linarith
  have hP : 0≤u^9*(a*u^2-(13/6)*u+a/2+2*a/27) := mul_nonneg (by positivity) hquad
  rw [← hu6,show u^3/a=u^3*(a/2) by rw [← hfrac]; ring]
  have hid : u^12 - ((3/2:ℝ)*u^4-u^3*(a/2))*u^6 - 8*((3/2:ℝ)*u^4-u^3*(a/2))^3/27 =
      u^9*(a*u^2-(13/6)*u+a/2+2*a/27) := by
    linear_combination (-(1/3)*u^10+(a*u^9)/27)*ha2
  nlinarith only [hid,hP]

theorem scalar_sharp (k m:ℕ) (R:ℝ) (hk:0<k) (hkm:k≤m)
    (hs : R ≥ (k:ℝ)^2/m + (Real.sqrt ((m:ℝ)-k))^3/(Real.sqrt 2*m))
    (h1 : R ≥ 2*(m:ℝ)/(m+1))
    (h2 : 2≤k → R ≥ 2*(k:ℝ)/m+2*((m:ℝ)-k)/(m+1)) :
    (k:ℝ)^(2/3:ℝ) ≤ R := by
  by_cases hsmall : k<3
  · have hcases : k=1∨k=2 := by omega
    rcases hcases with rfl|rfl
    · norm_num
      have hm : (1:ℝ)≤m := by exact_mod_cast hkm
      have hh : (1:ℝ)≤2*(m:ℝ)/(m+1) := (le_div_iff₀ (by positivity)).2 (by linarith)
      exact le_trans hh h1
    · let t : ℝ := (2:ℝ)^(2/3:ℝ)
      have ht3 : t^3=4 := by dsimp [t]; rw [cbrt_pow 2 (by norm_num)]; norm_num
      have htBound : t≤8/5 := by
        by_contra! h
        have hpow := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤8/5) (by decide : 3≠0)
        norm_num at hpow
        linarith
      change t≤R
      by_cases hm : m≥4
      · have hmr : (4:ℝ)≤m := by exact_mod_cast hm
        have hstrong : (8/5:ℝ)≤2*(m:ℝ)/(m+1) := (le_div_iff₀ (by positivity)).2 (by linarith)
        exact htBound.trans (hstrong.trans h1)
      · have hcases : m=2∨m=3 := by omega
        rcases hcases with rfl|rfl
        all_goals
          have hstrong := h2 (by norm_num)
          norm_num at hstrong
          linarith
  · let K : ℝ := k
    let t : ℝ := K^(2/3:ℝ)
    have hK : 0<K := by dsimp [K]; exact_mod_cast hk
    have ht : 0≤t := Real.rpow_nonneg (le_of_lt hK) _
    have ht3 : t^3=K^2 := cbrt_pow K (le_of_lt hK)
    have hK3 : 3≤K := by dsimp [K]; exact_mod_cast (show 3≤k by omega)
    have hKpow : K^(1/3:ℝ) ≥ 27/19 := by
      by_contra! h
      have hp := pow_lt_pow_left₀ h (Real.rpow_nonneg (le_of_lt hK) _) (by decide : 3≠0)
      rw [rpow_to_nat _ _ _ (le_of_lt hK)] at hp
      norm_num at hp
      linarith
    have hprod : t*K ≤ (19/27)*K^2 := by
      have heq : t*K^(1/3:ℝ)=K := by
        change K^(2/3:ℝ)*K^(1/3:ℝ)=K
        rw [← Real.rpow_add hK]
        norm_num
      have hle : (27/19:ℝ)*t≤K := by nlinarith [mul_nonneg ht (show 0≤K^(1/3:ℝ)-27/19 by linarith)]
      nlinarith [mul_nonneg (le_of_lt hK) (show 0≤(19/27:ℝ)*K-t by linarith)]
    change t≤R
    apply scalar_aux K (m:ℝ) R t hK (by dsimp [K]; exact_mod_cast hkm) ht _ hs
    rw [ht3]
    linarith
#print axioms scalar_nearperfect
#print axioms scalar_sharp
end AkbariRandic
