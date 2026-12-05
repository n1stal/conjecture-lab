module
public import BE1974OrdinaryFactorialGate

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

lemma ordinary_descFactorial_ratio_le_one {k j:ℕ}{h:ℝ}
    (hh:0<h)(hk:(k:ℝ)≤h) :
    (k.descFactorial j:ℝ)/h^j≤1 := by
  apply (div_le_one (by positivity : 0<h^j)).mpr
  have hnat:=Nat.descFactorial_le_pow k j
  have hreal : (k.descFactorial j:ℝ)≤(k:ℝ)^j := by exact_mod_cast hnat
  exact hreal.trans (pow_le_pow_left₀ (by positivity) hk _)

lemma ordinary_descFactorial_normalize (k j:ℕ)(hj:j≤k){h:ℝ}(hh:0<h) :
    (k.descFactorial j:ℝ)/h^j =
      (k.factorial:ℝ)/h^k * (h^(k-j)/((k-j).factorial:ℝ)) := by
  have hNat := Nat.factorial_mul_descFactorial hj
  have he : ((k-j).factorial:ℝ)*(k.descFactorial j:ℝ)=(k.factorial:ℝ) := by exact_mod_cast hNat
  have hp : h^k = h^j*h^(k-j) := by
    rw [←pow_add]
    congr 1
    omega
  rw [div_mul_div_comm,←he]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [hp]
  ring

/-- The exact binomial convolution upper bounds a product of two
nonnegative exponential-factorial terms. -/
lemma ordinary_factorial_split (a b:ℝ)(ha:0≤a)(hb:0≤b)(i j:ℕ) :
    (a^i/(i.factorial:ℝ))*(b^j/(j.factorial:ℝ)) ≤
      (a+b)^(i+j)/((i+j).factorial:ℝ) := by
  have hterm : a^i*b^j*((i+j).choose i:ℝ)≤(a+b)^(i+j) := by
    rw [add_pow]
    have hi : i∈range (i+j+1) := mem_range.mpr (by omega)
    have hsub : i+j-i=j := by omega
    have h := Finset.single_le_sum
      (s:=range (i+j+1)) (f:=fun r=>a^r*b^(i+j-r)*((i+j).choose r:ℝ))
      (fun r _=>by positivity) hi
    simpa only [hsub] using h
  have hNat:=Nat.choose_mul_factorial_mul_factorial (show i≤i+j by omega)
  rw [show i+j-i=j by omega] at hNat
  have he : ((i+j).choose i:ℝ)*(i.factorial:ℝ)*(j.factorial:ℝ)=
      ((i+j).factorial:ℝ) := by exact_mod_cast hNat
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [←he]
  calc
    (a^i*b^j)*(((i+j).choose i:ℝ)*(i.factorial:ℝ)*(j.factorial:ℝ)) =
        (a^i*b^j*((i+j).choose i:ℝ))*((i.factorial:ℝ)*(j.factorial:ℝ)) := by ring
    _ ≤ (a+b)^(i+j)*((i.factorial:ℝ)*(j.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right hterm (by positivity)

/-- For exponents up to M≤x, the exponential-factorial terms increase. -/
lemma ordinary_factorial_pressure_mono (x:ℝ){r M:ℕ}
    (hr:r≤M)(hx:(M:ℝ)≤x) :
    x^r/(r.factorial:ℝ)≤x^M/(M.factorial:ℝ) := by
  have hx0:0≤x := (by positivity : 0≤(M:ℝ)).trans hx
  have hNat:=Nat.factorial_mul_descFactorial (show M-r≤M by omega)
  rw [show M-(M-r)=r by omega] at hNat
  have he : (r.factorial:ℝ)*(M.descFactorial (M-r):ℝ)=(M.factorial:ℝ) := by
    exact_mod_cast hNat
  have hle : (M.descFactorial (M-r):ℝ)≤x^(M-r) := by
    have h : (M.descFactorial (M-r):ℝ)≤(M:ℝ)^(M-r) := by
      exact_mod_cast Nat.descFactorial_le_pow M (M-r)
    exact h.trans (pow_le_pow_left₀ (by positivity) hx _)
  have hp : x^M=x^r*x^(M-r) := by rw [←pow_add]; congr 1; omega
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [←he,hp]
  calc
    x^r*((r.factorial:ℝ)*(M.descFactorial (M-r):ℝ)) ≤
        x^r*((r.factorial:ℝ)*x^(M-r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ = _ := by ring

/-- Uniform high-support suppression with the exact published-candidate
constants. No limiting approximation occurs in this gate. -/
theorem ordinary_inclusion_multiplier_le_one {t j1 j2:ℕ}{h1 h2:ℝ}
    (ht:0<t)
    (hL:(622:ℝ)*(t:ℝ)≤h1)
    (hR:(69:ℝ)*(t:ℝ)≤h2)
    (hU:h1+h2≤(695:ℝ)*(t:ℝ))
    (hjl:j1≤622*t)(hjr:j2≤383*t)(hj:888*t≤j1+j2) :
    ((622*t).descFactorial j1:ℝ)/h1^j1 *
      ((383*t).descFactorial j2:ℝ)/h2^j2≤1 := by
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hh1:0<h1 := (by positivity : 0<(622:ℝ)*(t:ℝ)).trans_le hL
  have hh2:0<h2 := (by positivity : 0<(69:ℝ)*(t:ℝ)).trans_le hR
  let L:=622*t
  let R:=383*t
  let d1:=L-j1
  let d2:=R-j2
  let d:=d1+d2
  have hd : d≤117*t := by dsimp [d,d1,d2,L,R]; omega
  have hdR : ((117*t:ℕ):ℝ)≤(695:ℝ)*(t:ℝ) := by push_cast; nlinarith
  have hsplit :
      (h1^d1/(d1.factorial:ℝ))*(h2^d2/(d2.factorial:ℝ))≤
      ((695:ℝ)*(t:ℝ))^(117*t)/((117*t).factorial:ℝ) := calc
    _ ≤ (h1+h2)^d/(d.factorial:ℝ) :=
      ordinary_factorial_split _ _ hh1.le hh2.le _ _
    _ ≤ ((695:ℝ)*(t:ℝ))^d/(d.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hU _) (by positivity)
    _ ≤ _ := ordinary_factorial_pressure_mono _ hd hdR
  have hl : (L.factorial:ℝ)/h1^L≤(L.factorial:ℝ)/((622:ℝ)*(t:ℝ))^L :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hL _)
  have hr : (R.factorial:ℝ)/h2^R≤(R.factorial:ℝ)/((69:ℝ)*(t:ℝ))^R :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hR _)
  change (L.descFactorial j1:ℝ)/h1^j1 *
      (R.descFactorial j2:ℝ)/h2^j2≤1
  have hAssoc : ((L.descFactorial j1:ℝ)/h1^j1 * (R.descFactorial j2:ℝ))/h2^j2 =
      ((L.descFactorial j1:ℝ)/h1^j1) * ((R.descFactorial j2:ℝ)/h2^j2) := by ring
  rw [hAssoc, ordinary_descFactorial_normalize L j1 hjl hh1,
      ordinary_descFactorial_normalize R j2 hjr hh2]
  change ((L.factorial:ℝ)/h1^L * (h1^d1/(d1.factorial:ℝ))) *
      ((R.factorial:ℝ)/h2^R * (h2^d2/(d2.factorial:ℝ)))≤1
  calc
    _ = (((L.factorial:ℝ)/h1^L)*((R.factorial:ℝ)/h2^R)) *
         ((h1^d1/(d1.factorial:ℝ))*(h2^d2/(d2.factorial:ℝ))) := by ring
    _ ≤ (((L.factorial:ℝ)/((622:ℝ)*(t:ℝ))^L) *
          ((R.factorial:ℝ)/((69:ℝ)*(t:ℝ))^R)) *
          (((695:ℝ)*(t:ℝ))^(117*t)/((117*t).factorial:ℝ)) := by
      exact mul_le_mul (mul_le_mul hl hr (by positivity) (by positivity))
        hsplit (by positivity) (by positivity)
    _ ≤ 1 := by
      rw [div_mul_div_comm,div_mul_div_comm]
      apply (div_le_one (by positivity)).mpr
      exact factorial_high_gate t

#print axioms ordinary_descFactorial_ratio_le_one
#print axioms ordinary_inclusion_multiplier_le_one

end BenkoskiErdos1974
