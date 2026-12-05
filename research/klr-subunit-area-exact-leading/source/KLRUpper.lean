module
public import KLRBase
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory Metric
open scoped BigOperators Classical ENNReal

/-- A fixed bound for the principal logarithm on the disk of radius t about 1. -/
def klrLogBound (t:ℝ):ℝ:=4 + Real.pi + |Real.log (1-t)| + |Real.log (1+t)|

theorem klrLogBound_pos (t:ℝ) : 0<klrLogBound t:=by
  unfold klrLogBound
  positivity

lemma klrLogBound_at_least_four (t:ℝ):4≤klrLogBound t:=by
  unfold klrLogBound
  linarith [Real.pi_pos,abs_nonneg (Real.log (1-t)),abs_nonneg (Real.log (1+t))]

theorem near_one_norm_bounds {t:ℝ}{y:ℂ}(ht1:t<1)(hy:‖y-1‖<t) :
    0<‖y‖ ∧ 1-t<‖y‖ ∧ ‖y‖<1+t := by
  have h1:=norm_add_le (y-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at h1
  have h2:=norm_add_le (1-y) y
  rw [sub_add_cancel,norm_one,norm_sub_rev] at h2
  exact ⟨by linarith,by linarith,by linarith⟩

theorem near_one_log_bound {t:ℝ}{y:ℂ}(ht0:0<t)(ht1:t<1)(hy:‖y-1‖<t) :
    ‖Complex.log y‖≤klrLogBound t := by
  obtain ⟨hy0,hlo,hhi⟩:=near_one_norm_bounds ht1 hy
  have hloglo:=Real.log_le_log (show 0<1-t by linarith) hlo.le
  have hloghi:=Real.log_le_log hy0 hhi.le
  have hre : |Real.log ‖y‖| ≤ |Real.log (1-t)| + |Real.log (1+t)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (Real.log (1-t)),abs_nonneg (Real.log (1+t))]
    · linarith [le_abs_self (Real.log (1+t)),abs_nonneg (Real.log (1-t))]
  have h:=Complex.norm_le_abs_re_add_abs_im (Complex.log y)
  rw [Complex.log_re,Complex.log_im] at h
  unfold klrLogBound
  linarith [Complex.abs_arg_le_pi y]

/-- Powers of one primitive root give the literal monic polynomial X^n-1
on all n root occurrences, rather than a bound on an auxiliary set. -/
theorem rootPolynomial_primitive {n:ℕ}(hn:0<n){ζ:ℂ}(hz:IsPrimitiveRoot ζ n):
    rootPolynomial (fun i:Fin n=>ζ^i.val) = X^n-1 := by
  let a:=fun i:Fin n=>ζ^i.val
  have haj:Function.Injective a:=by
    intro i j h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt h)
  have hr (i:Fin n):(X^n-1:ℂ[X]).IsRoot (a i):=by
    change ((X^n-1:ℂ[X]).eval (a i))=0
    rw [eval_sub,eval_pow,eval_X,eval_one]
    change (ζ^i.val)^n-1=0
    rw [←pow_mul,mul_comm i.val n,pow_mul,hz.pow_eq_one,one_pow,sub_self]
  have hdiv : rootPolynomial a ∣ (X^n-1:ℂ[X]) := by
    unfold rootPolynomial
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C haj)
      (fun i=>dvd_iff_isRoot.mpr (hr i))
  have hM : (X^n-1:ℂ[X]).Monic:=by
    simpa using (monic_X_pow_sub_C (1:ℂ) hn.ne')
  have hD : (X^n-1:ℂ[X]).natDegree=n:=by
    simpa using (natDegree_X_pow_sub_C (n:=n) (1:ℂ))
  exact (eq_of_monic_of_dvd_of_natDegree_le (rootPolynomial_monic a) hM hdiv
    (by rw [rootPolynomial_degree,hD])).symm

/-- Every point of the strict subunit lemniscate of z^n-1 lies within a
constant/n of one of the n actual roots. Principal logarithms avoid any
choice of approximate angular/grid coordinates. -/
theorem unity_lemniscate_cover {n:ℕ}(hn:0<n){t:ℝ}(ht0:0<t)(ht1:t<1)
    {ζ:ℂ}(hz:IsPrimitiveRoot ζ n) :
    evalLemSet (rootPolynomial (fun i:Fin n=>ζ^i.val)) t⊆
      ⋃i:Fin n,Metric.ball (ζ^i.val) (4*klrLogBound t/(n:ℝ)) := by
  letI : NeZero n:=⟨hn.ne'⟩
  let a:=fun i:Fin n=>ζ^i.val
  let M:=klrLogBound t
  have hM:0<M:=klrLogBound_pos t
  have hM4:4≤M:=klrLogBound_at_least_four t
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hnC:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have ha:∀i,‖a i‖=1:=by
    intro i
    dsimp [a]
    rw [norm_pow,hz.norm'_eq_one hn.ne',one_pow]
  intro z hzE
  change z∈evalLemSet (rootPolynomial a) t at hzE
  have hz2:‖z‖<2:=by
    have h:=evalLemSet_disk_subset (fun i=>(ha i).le) ht1.le hzE
    simpa [Metric.mem_ball,dist_zero_right] using h
  have hy:‖z^n-1‖<t:=by
    change ‖(rootPolynomial a).eval z‖<t at hzE
    rw [rootPolynomial_primitive hn hz] at hzE
    simpa [eval_sub,eval_pow] using hzE
  by_cases hsmall:(n:ℝ)<M
  · refine Set.mem_iUnion.mpr ⟨⟨0,hn⟩,?_⟩
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖z-ζ^0‖<4*M/(n:ℝ)
    rw [pow_zero]
    have htri:‖z-1‖≤‖z‖+1:=by simpa using norm_sub_le z (1:ℂ)
    have hrad:4<4*M/(n:ℝ):=(lt_div_iff₀ hnR).2 (by linarith)
    linarith
  · have hnM:M≤(n:ℝ):=le_of_not_gt hsmall
    let y:=z^n
    have hy0:y≠0:=norm_pos_iff.mp (near_one_norm_bounds ht1 hy).1
    let u:=Complex.log y/(n:ℂ)
    let w:=Complex.exp u
    have hw:w≠0:=Complex.exp_ne_zero _
    have hu : ‖u‖≤M/(n:ℝ):=by
      change ‖Complex.log y/(n:ℂ)‖≤_
      rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (near_one_log_bound ht0 ht1 hy) hnR.le
    have hu1:‖u‖≤1:=hu.trans ((div_le_one hnR).2 hnM)
    have hwPow:w^n=y:=by
      change Complex.exp u ^ n=y
      rw [←Complex.exp_nat_mul]
      have he:(n:ℂ)*u=Complex.log y:=by
        unfold u
        field_simp [hnC]
      rw [he,Complex.exp_log hy0]
    let ξ:=z/w
    have hξpow:ξ^n=1:=by
      unfold ξ
      rw [div_pow,hwPow]
      change y/y=1
      exact div_self hy0
    have hξnorm:‖ξ‖=1:=Complex.norm_eq_one_of_pow_eq_one hξpow hn.ne'
    obtain ⟨i,hi,hei⟩:=hz.eq_pow_of_pow_eq_one hξpow
    refine Set.mem_iUnion.mpr ⟨⟨i,hi⟩,?_⟩
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖z-ζ^i‖<4*M/(n:ℝ)
    rw [hei]
    have he:z-ξ=ξ*(w-1):=by
      unfold ξ
      field_simp [hw] <;> ring
    rw [he,norm_mul,hξnorm,one_mul]
    have he1:‖w-1‖≤2*‖u‖:=Complex.norm_exp_sub_one_le hu1
    have he2:=mul_le_mul_of_nonneg_left hu (by norm_num:0≤(2:ℝ))
    have he3:2*(M/(n:ℝ))<4*M/(n:ℝ):=by
      have hpos:0<M/(n:ℝ):=div_pos hM hnR
      calc
        _ < 4*(M/(n:ℝ)):=by linarith only [hpos]
        _ = _:=by ring
    exact (he1.trans he2).trans_lt he3

/-- The actual planar area of the model z^n-1 is O_t(1/n) for every
fixed subunit level. All n roots are on the unit circle. -/
theorem klr_upper_subunit {t:ℝ}(ht0:0<t)(ht1:t<1) :
    ∃c>0,∀n:ℕ,0<n→∃a:Fin n→ℂ,(∀i,‖a i‖=1)∧
      evalLemArea (rootPolynomial a) t≤c/(n:ℝ) := by
  let M:=klrLogBound t
  have hM:0<M:=klrLogBound_pos t
  refine ⟨Real.pi*(4*M)^2,by positivity,?_⟩
  intro n hn
  let ζ:=Complex.exp (2*Real.pi*Complex.I/(n:ℂ))
  have hz:IsPrimitiveRoot ζ n:=Complex.isPrimitiveRoot_exp n hn.ne'
  let a:=fun i:Fin n=>ζ^i.val
  have ha:∀i,‖a i‖=1:=by
    intro i
    dsimp [a]
    rw [norm_pow,hz.norm'_eq_one hn.ne',one_pow]
  refine ⟨a,ha,?_⟩
  let r:=4*M/(n:ℝ)
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hr:0≤r:=by positivity
  have hcover:evalLemSet (rootPolynomial a) t⊆⋃i:Fin n,Metric.ball (a i) r:=
    unity_lemniscate_cover hn ht0 ht1 hz
  have hmeas:volume (evalLemSet (rootPolynomial a) t)≤
      ∑i:Fin n,volume (Metric.ball (a i) r):=
    (measure_mono hcover).trans (measure_iUnion_fintype_le volume _)
  have hfinite (i:Fin n):volume (Metric.ball (a i) r)≠⊤:=ne_of_lt measure_ball_lt_top
  have hfin:∑i:Fin n,volume (Metric.ball (a i) r)≠⊤:=
    ENNReal.sum_ne_top.mpr (fun i _=>hfinite i)
  unfold evalLemArea
  calc
    _≤(∑i:Fin n,volume (Metric.ball (a i) r)).toReal:=ENNReal.toReal_mono hfin hmeas
    _=∑i:Fin n,(volume (Metric.ball (a i) r)).toReal:=ENNReal.toReal_sum (fun i _=>hfinite i)
    _=∑i:Fin n,Real.pi*r^2:=by
      apply Finset.sum_congr rfl
      intro i _
      exact volume_ball_real (a i) hr
    _=(n:ℝ)*(Real.pi*r^2):=by simp
    _=Real.pi*(4*M)^2/(n:ℝ):=by unfold r;field_simp [hnR.ne'] <;> ring

#print axioms klr_upper_subunit

end KLR2025
