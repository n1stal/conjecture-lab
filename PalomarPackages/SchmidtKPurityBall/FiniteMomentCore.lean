module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

variable {Ω J : Type*} [Fintype Ω] [Nonempty Ω] [Fintype J]

theorem expect_re (f:Ω→ℂ):(𝔼 x,f x).re=𝔼 x,(f x).re:=by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp [Complex.div_ofReal_re,Complex.re_sum]

theorem expect_ofReal (f:Ω→ℝ):(↑(𝔼 x,f x):ℂ)=𝔼 x,(f x:ℂ):=by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

theorem expect_sum_swap {K:Type*}[Fintype K] (f:Ω→K→ℝ):
    (𝔼 x,∑i,f x i)=∑i,𝔼 x,f x i:=
  expect_sum_comm _ _ f

theorem expect_sum_swap_complex {K:Type*}[Fintype K] (f:Ω→K→ℂ):
    (𝔼 x,∑i,f x i)=∑i,𝔼 x,f x i:=
  expect_sum_comm _ _ f

theorem expect_nonneg' (f:Ω→ℝ)(h:∀x,0≤f x):0≤𝔼 x,f x:=
  expect_nonneg fun x _=>h x

theorem expect_sq_le_card (f:Ω→ℝ)(h:∀x,0≤f x):
    (𝔼 x,(f x)^2)≤(Fintype.card Ω:ℝ)*(𝔼 x,f x)^2:=by
  have key(x:Ω):f x≤(Fintype.card Ω:ℝ)*(𝔼 a,f a):=by
    rw [Fintype.card_mul_expect]
    exact single_le_sum (f:=f) (fun i _=>h i) (mem_univ x)
  calc
    _≤𝔼 x,((Fintype.card Ω:ℝ)*(𝔼 a,f a))*f x:=
      expect_le_expect (fun x _=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (key x) (h x))
    _=_:=by rw [←Finset.mul_expect];ring

theorem normSq_add_fourth_le (a b:ℂ):
    (normSq (a+b))^2≤(normSq a)^2+4*normSq a*(conj a*b).re+
      8*normSq a*normSq b+3*(normSq b)^2:=by
  have c:(a.re*b.re+a.im*b.im)^2≤(a.re^2+a.im^2)*(b.re^2+b.im^2):=by
    nlinarith only [sq_nonneg (a.re*b.im-a.im*b.re)]
  have d:0≤(a.re*b.re+a.im*b.im-(b.re^2+b.im^2))^2:=sq_nonneg _
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,←pow_two]
  nlinarith only [c,d]

/-- One-coordinate weighted fourth-moment bound. The scalar is uniform
in every coefficient and function on the fixed finite probability space. -/
theorem fourth_centered (a:ℂ)(s:Ω→ℂ)(hs:(𝔼 x,s x)=0):
    (𝔼 x,(normSq (a+s x))^2)≤
      (normSq a+((Fintype.card Ω:ℝ)+4)*(𝔼 x,normSq (s x)))^2:=by
  have mean:(𝔼 x,(conj a*s x).re)=0:=by
    rw [←expect_re,←Finset.mul_expect,hs,mul_zero,Complex.zero_re]
  have h:=expect_sq_le_card (fun x=>normSq (s x)) (fun x=>normSq_nonneg _)
  have non:0≤(𝔼 x,normSq (s x)):=expect_nonneg' _ (fun _=>normSq_nonneg _)
  calc
    _≤(𝔼 x,((normSq a)^2+4*normSq a*(conj a*s x).re+
       8*normSq a*normSq (s x)+3*(normSq (s x))^2)):=
      expect_le_expect (fun x _=>normSq_add_fourth_le a (s x))
    _=(normSq a)^2+8*normSq a*(𝔼 x,normSq (s x))+
          3*(𝔼 x,(normSq (s x))^2):=by
      simp only [expect_add_distrib,←Finset.mul_expect,mean,mul_zero,add_zero,
        Fintype.expect_const]
    _≤(normSq a)^2+8*normSq a*(𝔼 x,normSq (s x))+
        3*(Fintype.card Ω:ℝ)*(𝔼 x,normSq (s x))^2:=by
      nlinarith only [h]
    _≤_:=by
      have u:0≤(Fintype.card Ω:ℝ):=by positivity
      have v:0≤normSq a:=normSq_nonneg _
      have w:0≤(𝔼 x,normSq (s x))^2:=sq_nonneg _
      nlinarith only [mul_nonneg (mul_nonneg u v) non,
        mul_nonneg (sq_nonneg (Fintype.card Ω:ℝ)) w,mul_nonneg u w,mul_nonneg (by norm_num:0≤(16:ℝ)) w]

/-- Finite L2 Minkowski in a form using squared bounds, without
normalization, real square roots, or measure theory. -/
theorem expect_sum_square_le (f:J→Ω→ℝ)(b:J→ℝ)
    (hb:∀i,0≤b i)(h:∀i,(𝔼 x,(f i x)^2)≤(b i)^2):
    (𝔼 x,(∑i,f i x)^2)≤(∑i,b i)^2:=by
  have key(i j:J):(𝔼 x,f i x*f j x)≤b i*b j:=by
    have c:=expect_mul_sq_le_sq_mul_sq univ (f i) (f j)
    have d:(𝔼 x,(f i x)^2)*(𝔼 x,(f j x)^2)≤(b i)^2*(b j)^2:=
      mul_le_mul (h i) (h j) (expect_nonneg' _ (fun _=>sq_nonneg _)) (sq_nonneg _)
    have e:0≤b i*b j:=mul_nonneg (hb i) (hb j)
    apply le_of_not_gt
    intro q
    have v:0<𝔼 x,f i x*f j x:=e.trans_lt q
    have m:=mul_lt_mul'' q q e e
    rw [←pow_two,←pow_two,mul_pow] at m
    linarith only [m,c,d]
  simp only [pow_two,sum_mul,mul_sum]
  simp only [expect_sum_comm]
  exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>key j i))

/-- Two finite Cauchy--Schwarz steps: a fourth-moment bound controls
the second moment by the mean square for pointwise nonnegative f. -/
theorem expect_second_from_fourth (f:Ω→ℝ)(hf:∀x,0≤f x)(C:ℝ)
    (h:(𝔼 x,(f x)^4)≤C^2*(𝔼 x,(f x)^2)^2):
    (𝔼 x,(f x)^2)≤C^2*(𝔼 x,f x)^2:=by
  let A:=𝔼 x,(f x)^2
  let B:=𝔼 x,f x
  let E:=𝔼 x,(f x)^3
  let D:=𝔼 x,(f x)^4
  have an:0≤A:=expect_nonneg' _ (fun _=>sq_nonneg _)
  have bn:0≤B:=expect_nonneg' _ hf
  have en:0≤E:=expect_nonneg' _ (fun _=>pow_nonneg (hf _) _)
  have cs1:=expect_mul_sq_le_sq_mul_sq univ
    (fun x=>Real.sqrt (f x)) (fun x=>f x*Real.sqrt (f x))
  simp only [mul_pow,Real.sq_sqrt (hf _)] at cs1
  have cs1':A^2≤B*E:=by
    have e1:(fun x=>Real.sqrt (f x)*(f x*Real.sqrt (f x)))=(fun x=>(f x)^2):=by
      funext x
      calc
        _=f x*(Real.sqrt (f x))^2:=by ring
        _=_:=by rw [Real.sq_sqrt (hf x)];ring
    have e2:(fun x=>(f x)^2*f x)=(fun x=>(f x)^3):=by funext x;ring
    rw [e1,e2] at cs1
    exact cs1
  have cs2:=expect_mul_sq_le_sq_mul_sq univ f (fun x=>(f x)^2)
  have cs2':E^2≤A*D:=by
    have e1:(fun x=>f x*(f x)^2)=(fun x=>(f x)^3):=by funext x;ring
    rw [e1] at cs2
    have e2:(fun x=>((f x)^2)^2)=(fun x=>(f x)^4):=by funext x;ring
    rw [e2] at cs2
    exact cs2
  by_cases az:A=0
  · change A≤C^2*B^2
    rw [az];positivity
  have ap:0<A:=lt_of_le_of_ne an (Ne.symm az)
  have eq1:A^4≤B^2*E^2:=by
    have e:=mul_le_mul cs1' cs1' (sq_nonneg A) (mul_nonneg bn en)
    nlinarith only [e]
  have eq2:B^2*E^2≤B^2*(A*D):=mul_le_mul_of_nonneg_left cs2' (sq_nonneg B)
  have eq3:B^2*(A*D)≤B^2*(A*(C^2*A^2)):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h an) (sq_nonneg B)
  have eq4:A^4≤B^2*(A*(C^2*A^2)):=eq1.trans (eq2.trans eq3)
  change A≤C^2*B^2
  apply (le_of_mul_le_mul_right _ (pow_pos ap 3))
  nlinarith only [eq4]

#print axioms fourth_centered
#print axioms expect_sum_square_le
#print axioms expect_second_from_fourth
end
end SchmidtCollar
