module

public import OriginCircleReal

@[expose] public section

noncomputable section

namespace Erdos1976Origin

open Complex
open scoped ComplexConjugate

private theorem re_pow_cheb (z : ℂ) (r : ℝ) (hr : 0 < r) (hz : ‖z‖=r) :
    ∀ k : ℕ, (z^k).re = r^k*T k (z.re/r) := by
  have hnorm : z.re^2+z.im^2 = r^2 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz,Complex.normSq_apply] at h
    nlinarith
  have hquad : z^2 = ((2*z.re:ℝ):ℂ)*z-((r^2:ℝ):ℂ) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.sub_re]
      nlinarith
    · simp [pow_two, Complex.mul_im, Complex.sub_im]
      ring
  have hrec (k : ℕ) : (z^(k+2)).re = 2*z.re*(z^(k+1)).re-r^2*(z^k).re := by
    have he : z^(k+2)=((2*z.re:ℝ):ℂ)*z^(k+1)-((r^2:ℝ):ℂ)*z^k := by
      rw [pow_add z k 2,pow_add z k 1,hquad,pow_one]
      ring
    have hh := congrArg Complex.re he
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hh
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [T]
  | one =>
    simp [T]
    field_simp [hr.ne']
  | more k hk hk' =>
    rw [hrec,hk,hk']
    simp only [T]
    rw [pow_add r k 2,pow_add r k 1,pow_one]
    field_simp [hr.ne'] <;> ring

private theorem cheb_bound_from_complex (z : ℂ) (r : ℝ) (hr : 0 < r) (hz : ‖z‖=r) (k : ℕ) :
    |T k (z.re/r)|≤1 := by
  have hp := Complex.abs_re_le_norm (z^k)
  rw [re_pow_cheb z r hr hz k,norm_pow,hz,abs_mul,abs_of_pos (pow_pos hr k)] at hp
  exact le_of_mul_le_mul_left (by simpa using hp) (pow_pos hr k)

private theorem cross_pow (z : ℂ) (r : ℝ) (hr : 0<r) (hr7 : r^7=2) (hz : ‖z‖=r)
    (a b : ℕ) (hab : a+b=7) :
    (conj (z^7)*z^a).re = 2*r^a*T b (z.re/r) := by
  have hnorm : z*conj z = ((r^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  have he : conj (z^7)*z^a = (((r^2:ℝ):ℂ)^a)*conj (z^b) := by
    calc
      conj (z^7)*z^a = (z*conj z)^a*conj (z^b) := by
        rw [←hab,pow_add]
        simp only [map_mul,map_pow,mul_pow]
        ring
      _ = _ := by rw [hnorm]
  rw [he,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,re_pow_cheb z r hr hz b]
  have hab' : r^a*r^b=2 := by rw [←pow_add,hab,hr7]
  have hr2 : (r^2)^a=(r^a)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [hr2]
  have hh := congrArg (fun u : ℝ => r^a*T b (z.re/r)*u) hab'
  nlinarith [hh]

private theorem cross_formula (z : ℂ) (r : ℝ) (hr : 0<r) (hr7 : r^7=2) (hz : ‖z‖=r) :
    2*(conj (1-z^7)*D z).re=G r (z.re/r) := by
  have H (a b : ℕ) (hab : a+b=7) :
      (conj (1-z^7)*z^a).re = r^a*T a (z.re/r)-2*r^a*T b (z.re/r) := by
    rw [map_sub,map_one,sub_mul,one_mul,Complex.sub_re,
      re_pow_cheb z r hr hz a,cross_pow z r hr hr7 hz a b hab]
  have h1 := H 1 6 (by decide)
  have h2 := H 2 5 (by decide)
  have h3 := H 3 4 (by decide)
  have h4 := H 4 3 (by decide)
  have h5 := H 5 2 (by decide)
  have h6 := H 6 1 (by decide)
  have he : conj (1-z^7)*D z =
      conj (1-z^7)*z-conj (1-z^7)*z^6+
      12*(conj (1-z^7)*z^2-conj (1-z^7)*z^5)+
      64*(conj (1-z^7)*z^3-conj (1-z^7)*z^4) := by
    unfold D
    ring
  rw [he]
  have h12 (u : ℂ) : ((12:ℂ)*u).re=12*u.re := by norm_num [Complex.mul_re]
  have h64 (u : ℂ) : ((64:ℂ)*u).re=64*u.re := by norm_num [Complex.mul_re]
  simp only [Complex.add_re,Complex.sub_re,h12,h64]
  simp only [pow_one] at h1
  rw [h1,h2,h3,h4,h5,h6]
  norm_num [G,pair] <;> ring

private theorem normSq_decomp (z : ℂ) :
    Complex.normSq (P z)=Complex.normSq (1-z^7)+eps*(2*(conj (1-z^7)*D z).re)+
    eps^2*Complex.normSq (D z) := by
  unfold P
  simp only [Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  ring

private theorem baseline_square (z : ℂ) (r : ℝ) (hr : 0<r) (hr7:r^7=2) (hz : ‖z‖=r) :
    Complex.normSq (1-z^7)-1=4*(1-z.re/r)*B (z.re/r)^2 := by
  have hn : Complex.normSq (z^7)=4 := by rw [Complex.normSq_eq_norm_sq,norm_pow,hz,hr7]; norm_num
  have hre := re_pow_cheb z r hr hz 7
  rw [hr7] at hre
  have hsub : Complex.normSq (1-z^7)=1+Complex.normSq (z^7)-2*(z^7).re := by
    rw [Complex.normSq_sub]
    simp only [Complex.normSq_one, one_mul, Complex.conj_re]
  rw [hsub,hn,hre]
  simp [T,B]
  ring

/-- The circle of radius r with r^7=2 is inaccessible to the left of the cut. -/
theorem circle_forbidden (r : ℝ) (hr : 0<r) (hr7 : r^7=2) (z : ℂ)
    (hz : ‖z‖=r) (hleft : z.re≤cutX) : 1 < ‖P z‖ := by
  have hr' : 1<r := by
    by_contra! h
    have h' := pow_le_pow_of_le_one hr.le h (show 0≤7 by decide)
    rw [hr7,pow_zero] at h'
    norm_num at h'
  have habs := Complex.abs_re_le_norm z
  rw [hz] at habs
  have hwlo : -1≤z.re/r := by
    apply (le_div_iff₀ hr).2
    linarith [(abs_le.mp habs).1]
  have hwhi : z.re/r≤cutX := by
    apply (div_le_iff₀ hr).2
    exact hleft.trans (by nlinarith [mul_nonneg cutX_pos.le (sub_nonneg.mpr hr'.le)])
  have hT : ∀ k≤7, |T k (z.re/r)|≤1 := by
    intro k hk
    exact cheb_bound_from_complex z r hr hz k
  have hpos := circle_real_positive r (z.re/r) hr' hr7 hwlo hwhi hT
  have hbase := baseline_square z r hr hr7 hz
  have hcross := cross_formula z r hr hr7 hz
  have hn := normSq_decomp z
  rw [hcross] at hn
  have hnonneg : 0≤eps^2*Complex.normSq (D z) := mul_nonneg (sq_nonneg eps) (Complex.normSq_nonneg _)
  have hnorm : 1<Complex.normSq (P z) := by linarith
  rw [Complex.normSq_eq_norm_sq] at hnorm
  by_contra! h
  nlinarith [norm_nonneg (P z)]

end Erdos1976Origin
