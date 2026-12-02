module
public import RandicScalar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
@[expose] public section
namespace AkbariRandic
noncomputable def sharpConst : ℝ := (3:ℝ)*2^(-(1/3:ℝ))

theorem sharpConst_cube : sharpConst^3=27/2 := by
  unfold sharpConst
  rw [mul_pow,←Real.rpow_natCast (2^(-(1/3:ℝ))) 3,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem sharpConst_pos : 0<sharpConst := by
  unfold sharpConst
  positivity

theorem sharpConst_le_three : sharpConst≤3 := by
  unfold sharpConst
  have h : (2:ℝ)^(-(1/3:ℝ))≤2^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  norm_num at h
  linarith

theorem asym_scalar (q R a e δ j DL DH : ℝ)
    (hq:0<q) (hR:R≤3*q^2) (ha:0≤a) (he:0≤e) (hd0:0≤δ) (hd:δ≤1/2)
    (hj:(1-δ)*q^3≤j) (hL:0<DL) (hH:0<DH)
    (hLa:DL≤a+e*q^4) (hHa:DH≤a+e*q^4)
    (hbound:2*j^2/DL+(Real.sqrt a)^3/Real.sqrt (DL*DH)≤R) :
    (sharpConst-24*δ-18*e)*q^2≤R := by
  let A := a+e*q^4
  have hA:0<A := lt_of_lt_of_le hL hLa
  have hsq:0<(Real.sqrt (DL*DH)) := Real.sqrt_pos.2 (mul_pos hL hH)
  have hsqA:Real.sqrt (DL*DH)≤A := by
    rw [←Real.sqrt_sq (le_of_lt hA)]
    apply Real.sqrt_le_sqrt
    calc
      DL*DH ≤ A*A := mul_le_mul hLa hHa (le_of_lt hH) (le_of_lt hA)
      _ = A^2 := by ring
  have hj0:0≤(1-δ)*q^3 := mul_nonneg (by linarith) (by positivity)
  have hj2:((1-δ)*q^3)^2≤j^2 := pow_le_pow_left₀ hj0 hj _
  have hterm1:2*((1-δ)*q^3)^2/A≤2*j^2/DL := by
    calc
      2*((1-δ)*q^3)^2/A ≤ 2*j^2/A := div_le_div_of_nonneg_right (by linarith only [hj2]) (le_of_lt hA)
      _ ≤ 2*j^2/DL := div_le_div_of_nonneg_left (by positivity) hL hLa
  have hterm2:(Real.sqrt a)^3/A≤(Real.sqrt a)^3/Real.sqrt (DL*DH) :=
    div_le_div_of_nonneg_left (by positivity) hsq hsqA
  have hmain : 2*((1-δ)*q^3)^2+(Real.sqrt a)^3≤R*A := by
    apply (div_le_iff₀ hA).1
    rw [add_div]
    linarith only [hterm1,hterm2,hbound]
  have hhalf : (q^3/2)≤(1-δ)*q^3 := by
    nlinarith [mul_nonneg (show 0≤1/2-δ by linarith) (show 0≤q^3 by positivity)]
  have hhalf2 := pow_le_pow_left₀ (show 0≤q^3/2 by positivity) hhalf 2
  have hR_A : R*A≤3*q^2*A := mul_le_mul_of_nonneg_right hR (le_of_lt hA)
  have hAlo : q^4/6≤A := by
    have h : q^6/2≤3*q^2*A := by nlinarith only [hmain,hhalf2,hR_A,show 0≤(Real.sqrt a)^3 by positivity]
    apply (le_of_mul_le_mul_left ?_ (by positivity : 0<q^2))
    nlinarith only [h]
  let x := Real.sqrt a
  let s := sharpConst
  have hs0:0<s := sharpConst_pos
  have hs3:s^3=27/2 := sharpConst_cube
  have hx:0≤x := Real.sqrt_nonneg _
  have hx2:x^2=a := Real.sq_sqrt ha
  have hopt : s*a*q^2≤2*q^6+x^3 := by
    have hp : 0≤(x-2*s*q^2/3)^2*(x+s*q^2/3) := mul_nonneg (sq_nonneg _) (by positivity)
    have hiden : (x-2*s*q^2/3)^2*(x+s*q^2/3)=x^3-s*a*q^2+2*q^6 := by
      linear_combination (-s*q^2)*hx2+(4/27*q^6)*hs3
    rw [hiden] at hp
    linarith only [hp]
  have hh : 2*q^6-4*δ*q^6≤2*((1-δ)*q^3)^2 := by
    have h : 0≤δ^2*q^6 := by positivity
    nlinarith only [h]
  have hprod : s*a*q^2-4*δ*q^6≤R*A := by
    change 2*((1-δ)*q^3)^2+x^3≤R*A at hmain
    linarith only [hopt,hh,hmain]
  have hse : s*e*q^6≤3*e*q^6 := by
    have h := sharpConst_le_three
    change s≤3 at h
    nlinarith only [mul_nonneg (show 0≤3-s by linarith) (show 0≤e*q^6 by positivity)]
  have hfinal : s*A*q^2-(4*δ+3*e)*q^6≤R*A := by
    dsimp [A]
    nlinarith only [hse,hprod]
  have he0 : 0≤(24*δ+18*e)*q^2 := by positivity
  have hErr : (24*δ+18*e)*q^2*(q^4/6)≤(24*δ+18*e)*q^2*A :=
    mul_le_mul_of_nonneg_left hAlo he0
  have hFinal : ((s-24*δ-18*e)*q^2)*A≤R*A := by
    nlinarith only [hErr,hfinal]
  exact le_of_mul_le_mul_right hFinal hA

theorem asym_parameters (ε:ℝ) (hε:0<ε) :
    ∃ T:ℝ,∃ N:ℕ,10000≤T∧0<N∧
      24*(36/T)+18*(6/Real.sqrt T+36/N+1296/T)≤ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (100:ℝ) (48600/ε))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (1296/ε))
  have hm9 : 100<(M:ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hn1 : 1<(N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hm0 : 0<(M:ℝ) := by linarith
  have hn0 : 0<(N:ℝ) := by linarith
  have hM2 : 48600/ε<(M:ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hN2 : 1296/ε<(N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨(M:ℝ)^2,N,by nlinarith,by exact_mod_cast hn0,?_⟩
  rw [Real.sqrt_sq (le_of_lt hm0)]
  have hInv : (24300:ℝ)/(M:ℝ)≤ε/2 := by
    apply (div_le_iff₀ hm0).2
    have ht := (div_lt_iff₀ hε).1 hM2
    nlinarith
  have hInv2 : (648:ℝ)/(N:ℝ)≤ε/2 := by
    apply (div_le_iff₀ hn0).2
    have ht := (div_lt_iff₀ hε).1 hN2
    nlinarith
  have hmSq : (M:ℝ)≤(M:ℝ)^2 := by nlinarith
  have hInvM : (24192:ℝ)/(M:ℝ)^2≤24192/(M:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hm0 hmSq
  have hEquiv : 24*(36/(M:ℝ)^2)+18*(6/(M:ℝ)+36/(N:ℝ)+1296/(M:ℝ)^2) =
      24192/(M:ℝ)^2+108/(M:ℝ)+648/(N:ℝ) := by ring
  rw [hEquiv]
  have hsum : (24192:ℝ)/(M:ℝ)+108/(M:ℝ)=24300/(M:ℝ) := by ring
  linarith only [hInvM,hInv,hInv2,hsum]
#print axioms asym_scalar
end AkbariRandic
