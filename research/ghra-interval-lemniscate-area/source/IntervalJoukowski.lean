module
public import IntervalJoukowskiAlgebra

@[expose] public section
noncomputable section
namespace GhRaInterval2026
open Polynomial Finset Complex
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- Outside the forward cone, the exterior Joukowski radial surplus is
quantitatively large. All variables are actual complex coordinates. -/
theorem joukowski_nonforward {z u:ℂ}(hu:u≠0)(hur:1≤‖u‖)
    (hz:z=-(u+u⁻¹))(hangle:(z+2).re < ‖z+2‖/2):
    ‖z+2‖≤4*(‖u‖-1)^2:=by
  let r:=‖u‖
  have hr:0<r:=norm_pos_iff.mpr hu
  have hru:1≤r:=hur
  have hsq:‖u-1‖^2=r^2-2*u.re+1:=by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq]
    simp [r] <;> ring
  have hnorm:‖z+2‖=(r^2-2*u.re+1)/r:=by
    have hident:z+2= -((u-1)^2/u):=by
      rw [hz]
      field_simp [hu] <;> ring
    rw [hident,norm_neg,norm_div,norm_pow,hsq]
  have hre:(z+2).re=2-u.re-u.re/r^2:=by
    rw [hz,Complex.add_re,Complex.neg_re,Complex.add_re,Complex.inv_re,
      Complex.normSq_eq_norm_sq]
    norm_num [r] <;> ring
  have hd:‖z+2‖-(z+2).re=(r-1)^2/r*(1+u.re/r):=by
    rw [hnorm,hre]
    field_simp [hr.ne'] <;> ring
  have hrea:u.re≤r:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hfrac:u.re/r≤1:=(div_le_one hr).2 hrea
  have hpow:0≤(r-1)^2/r:=by positivity
  have hmul:(r-1)^2/r*(1+u.re/r)≤((r-1)^2/r)*2:=
    mul_le_mul_of_nonneg_left (by linarith) hpow
  have hrle:(r-1)^2/r≤(r-1)^2:=div_le_self (sq_nonneg _) hru
  linarith only [hangle,hd,hmul,hrle]

/-- Real and imaginary coordinate bounds in the small Chebyshev modulus
region. The key radial estimate is finite Bernoulli, not an asymptotic. -/
theorem intervalQ_small_rectangle {n:ℕ}(hn:0<n){z:ℂ}{ε:ℝ}
    (he:ε≤1)(h:‖(intervalQ n).eval z‖<ε):
    |z.re|<3 ∧ |z.im|<2*ε/n:=by
  obtain ⟨u,hu,hr,hz⟩:=exists_joukowski z
  let r:=‖u‖
  have hr0:0<r:=norm_pos_iff.mpr hu
  have hr1:1≤r:=hr
  have hε:0<ε:=(norm_nonneg _).trans_lt h
  have hq:‖u^n+(u⁻¹)^n‖<ε:=by
    rw [intervalQ_eval_joukowski n hu hz,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
    exact h
  have htri:‖u^n‖≤‖u^n+(u⁻¹)^n‖+‖(u⁻¹)^n‖:=by
    simpa only [add_sub_cancel_right] using norm_sub_le (u^n+(u⁻¹)^n) ((u⁻¹)^n)
  rw [norm_pow,norm_pow,norm_inv] at htri
  change r^n≤‖u^n+(u⁻¹)^n‖+(r⁻¹)^n at htri
  have hinv:r⁻¹≤1:=inv_le_one_of_one_le₀ hr1
  have hinvp:(r⁻¹)^n≤1:=pow_le_one₀ (by positivity) hinv
  have hbern:1+(n:ℝ)*(r-1)≤r^n:=by
    have hb:=one_add_mul_le_pow (a:=r-1) (by linarith : (-2:ℝ)≤r-1) n
    rw [show 1+(r-1)=r by ring] at hb
    exact hb
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hrad:r-1<ε/(n:ℝ):=(lt_div_iff₀ hN).2 (by nlinarith only [htri,hq,hinvp,hbern])
  have hratio:ε/(n:ℝ)≤1:=(div_le_one hN).2 (by
    have hN1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
    linarith)
  have hre:|z.re|≤r+r⁻¹:=by
    calc
      _≤‖z‖:=Complex.abs_re_le_norm _
      _=‖u+u⁻¹‖:=by rw [hz,norm_neg]
      _≤r+r⁻¹:=by simpa only [norm_inv,r] using norm_add_le u u⁻¹
  refine ⟨by linarith,?_⟩
  have him:z.im= -(u.im*(1-1/r^2)):=by
    rw [hz,Complex.neg_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    change -(u.im+(-u.im)/r^2)=_
    ring
  have hf:0≤1-1/r^2:=sub_nonneg.mpr ((div_le_one (by positivity)).2 (by nlinarith))
  have hinv':2-r≤1/r:=by
    apply (le_div_iff₀ hr0).2
    nlinarith [sq_nonneg (r-1)]
  calc
    |z.im| = |u.im| * (1-1/r^2):=by rw [him,abs_neg,abs_mul,abs_of_nonneg hf]
    _≤r*(1-1/r^2):=mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm u) hf
    _=r-1/r:=by field_simp [hr0.ne'] <;> ring
    _≤2*(r-1):=by linarith
    _<2*ε/n:=by rw [mul_div_assoc]; linarith only [hrad]

#print axioms joukowski_nonforward
#print axioms intervalQ_small_rectangle
end GhRaInterval2026
