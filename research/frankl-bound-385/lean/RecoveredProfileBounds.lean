import RecoveredFeatureArithmetic
import RecoveredDiagonal
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklRecovery.Features
open FranklEntropy Scalar
variable {A:Type}[Fintype A]

theorem actual_defect_square (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1):
    (actualProfile R x).defect≤(∑a,R.mass a*sqrt (DX (x a)))^2:=by
  unfold actualProfile
  have Eq (a:A):sqrt (DX (x a))=sqrt 2 * sqrt (entropyJ (x a)):=by
    rw [←Real.sqrt_mul (show 0≤(2:ℝ) by norm_num)]
    congr 1
    unfold DX entropyDefect entropyJ
    ring
  have h(a b:A):entropyDefect (x a) (x b)≤sqrt (DX (x a))*sqrt (DX (x b)):=by
    rw [Eq,Eq]
    have E:sqrt 2 * sqrt (entropyJ (x a)) * (sqrt 2*sqrt (entropyJ (x b)))=
        2*sqrt (entropyJ (x a))*sqrt (entropyJ (x b)):=by
      have H:=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
      linear_combination (sqrt (entropyJ (x a))*sqrt (entropyJ (x b)))*H
    rw [E]
    exact entropyDefect_le (x0 a) (x1 a) (x0 b) (x1 b)
  calc
    _≤∑a,∑b,R.mass a*R.mass b*(sqrt (DX (x a))*sqrt (DX (x b))):=
      Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (h a b)
        (mul_nonneg (R.nonneg a) (R.nonneg b))))
    _=_:=by
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Generic diagonal factorization combined with PSD Cauchy.
This applies both to the core phi/d identity and to the low-entropy tail. -/
theorem defect_factor_bound (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1)
    (f g:ℝ→ℝ)(hf:∀a,0≤f (x a))(hg:∀a,0≤g (x a))
    (h:∀a,DX (x a)≤f (x a)*g (x a)):
    (actualProfile R x).defect≤expect R x f*expect R x g:=by
  let F(a:A):=sqrt (R.mass a*f (x a))
  let G(a:A):=sqrt (R.mass a*g (x a))
  have hfg(a:A): R.mass a*sqrt (DX (x a))≤F a*G a:=by
    unfold F G
    rw [←sqrt_mul (mul_nonneg (R.nonneg a) (hf a))]
    have E:R.mass a*f (x a)*(R.mass a*g (x a))=
        (R.mass a)^2*(f (x a)*g (x a)):=by ring
    rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (R.nonneg a)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (h a)) (R.nonneg a)
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hfg a)
  have hn:0≤∑a,R.mass a*sqrt (DX (x a)):=Finset.sum_nonneg (fun a _=>mul_nonneg (R.nonneg a) (sqrt_nonneg _))
  have h2: (∑a,R.mass a*sqrt (DX (x a)))^2≤(∑a,F a*G a)^2:=
    pow_le_pow_left₀ hn hs 2
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset A) F G
  have hf2(a:A):F a^2=R.mass a*f (x a):=sq_sqrt (mul_nonneg (R.nonneg a) (hf a))
  have hg2(a:A):G a^2=R.mass a*g (x a):=sq_sqrt (mul_nonneg (R.nonneg a) (hg a))
  simp only [hf2,hg2] at hcs
  exact (actual_defect_square R x x0 x1).trans (h2.trans hcs)

theorem core_defect_bound (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1)
    (hD:∀y,0≤y→y≤1→DX y=ph y*(Q*ph y-d y))
    (hd0:∀y,0≤y→y≤1→0≤d y)(hd1:∀y,0≤y→y≤1→d y≤Q*ph y)
    (a b:ℝ)(ha:a≤(actualProfile R x).p)(hb:(actualProfile R x).p≤b)
    (hQ:0≤Q ∧ Q≤Qhi):
    (actualProfile R x).defect≤Qhi*((a+b)*(actualProfile R x).p-a*b)-a*(actualProfile R x).d:=by
  let X:=actualProfile R x
  have h:=defect_factor_bound R x x0 x1 ph (fun x=>Q*ph x-d x)
    (fun a=>(ph_unit (x0 a) (x1 a)).1)
    (fun a=>sub_nonneg.mpr (hd1 _ (x0 a) (x1 a))) (fun a=>(hD _ (x0 a) (x1 a)).le)
  have hE:expect R x (fun x=>Q*ph x-d x)=Q*X.p-X.d:=by
    unfold X actualProfile expect
    simp_rw [mul_sub,Finset.sum_sub_distrib,mul_left_comm (R.mass _),←Finset.mul_sum]
  rw [hE] at h
  change X.defect≤X.p*(Q*X.p-X.d) at h
  have p0:0≤X.p:=Finset.sum_nonneg (fun j _=>mul_nonneg (R.nonneg j) (ph_unit (x0 j) (x1 j)).1)
  have d0:0≤X.d:=Finset.sum_nonneg (fun j _=>mul_nonneg (R.nonneg j) (hd0 _ (x0 j) (x1 j)))
  have chord:(X.p)^2≤(a+b)*X.p-a*b:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have bound:=mul_le_mul_of_nonneg_left chord hQ.1
  have chord0:0≤(a+b)*X.p-a*b:=(sq_nonneg X.p).trans chord
  have qbound:=mul_le_mul_of_nonneg_right hQ.2 chord0
  have dbound:=mul_le_mul_of_nonneg_right ha d0
  change X.defect≤Qhi*((a+b)*X.p-a*b)-a*X.d
  nlinarith only [h,bound,qbound,dbound]

theorem actual_entropy_bounds (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1):
    0≤(actualProfile R x).e ∧ (actualProfile R x).e≤1:=by
  constructor
  · exact Finset.sum_nonneg (fun a _=>mul_nonneg (R.nonneg a) (binEntropy_nonneg (x0 a) (x1 a)))
  · change ∑a,R.mass a*binEntropy (x a)≤1
    rw [←R.total]
    apply Finset.sum_le_sum
    intro a _
    have E:binEntropy (x a)≤1:=binEntropy_le_log_two.trans (by linarith only [FranklMaxCert.log_two_20digits.2])
    exact (mul_le_mul_of_nonneg_left E (R.nonneg a)).trans_eq (mul_one _)

theorem actual_phi_core (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1)
    (h:∀y,0≤y→y≤1→binEntropy y≤4/5*ph y+27/400)
    (he:z0≤(actualProfile R x).e):
    (61/320:ℝ)≤(actualProfile R x).p ∧ (actualProfile R x).p≤1:=by
  let X:=actualProfile R x
  have H:∑a,R.mass a*binEntropy (x a)≤∑a,R.mass a*(4/5*ph (x a)+27/400):=
    Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (h _ (x0 a) (x1 a)) (R.nonneg a))
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (R.mass _),←Finset.mul_sum,←Finset.sum_mul,R.total] at H
  simp only [one_mul,mul_one] at H
  change X.e≤4/5*X.p+27/400 at H
  constructor
  · change 61/320≤X.p
    unfold z0 at he
    change 11/50≤X.e at he
    linarith only [he,H]
  · change ∑a,R.mass a*ph (x a)≤1
    rw [←R.total]
    exact Finset.sum_le_sum (fun a _=>(mul_le_mul_of_nonneg_left (ph_unit (x0 a) (x1 a)).2 (R.nonneg a)).trans_eq (mul_one _))

#print axioms core_defect_bound
#print axioms actual_phi_core
end FranklRecovery.Features
