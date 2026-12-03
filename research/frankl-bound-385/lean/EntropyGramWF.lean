import EntropyBinaryKLWF
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open scoped BigOperators
open Filter
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy

def gramWt (n:ℕ):ℝ:=1/((n+1:ℝ)*(n+2:ℝ))
def gramG (x:ℝ):ℝ:=-(1-x)/x*Real.log (1-x)
def gramK (x y:ℝ):ℝ:=gramG x+gramG y-gramG (x*y)
def gramTerm (x y:ℝ) (n:ℕ):ℝ:=gramWt n*(1-x^(n+1))*(1-y^(n+1))
def entropyDefect (x y:ℝ):ℝ:=x*Real.binEntropy y+y*Real.binEntropy x-Real.binEntropy (x*y)
def entropyJ (x:ℝ):ℝ:=x*Real.binEntropy x-Real.binEntropy (x*x)/2

theorem gramWt_sum_range (n:ℕ):∑ k∈Finset.range n,gramWt k=1-1/(n+1:ℝ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,gramWt]
    push_cast
    field_simp
    ring

theorem gramWt_hasSum:HasSum gramWt 1:=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (by intro i;unfold gramWt;positivity) 1).mpr
  simp_rw [gramWt_sum_range]
  have h:Tendsto (fun n:ℕ=>(n+1:ℝ)) atTop atTop:=by
    convert (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp
  have hh:=tendsto_inv_atTop_zero.comp h
  change Tendsto (fun n:ℕ=>(n+1:ℝ)⁻¹) atTop (nhds 0) at hh
  have h1:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (nhds 1):=tendsto_const_nhds
  simpa only [one_div,sub_zero] using h1.sub hh

theorem gram_pow_hasSum {x:ℝ} (hx:0<x) (hx':x<1):
    HasSum (fun n:ℕ=>gramWt n*x^(n+1)) (1-gramG x):=by
  have h:=Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hx])
  have h1:HasSum (fun n:ℕ=>x^(n+2)/(n+2:ℝ)) (-Real.log (1-x)-x):=by
    have hh:HasSum (fun n:ℕ=>x^(n+1+1)/((n+1:ℕ)+1:ℝ))
        (-Real.log (1-x)-∑ i∈Finset.range 1,x^(i+1)/(i+1:ℝ)):=by
      have hh:=(hasSum_nat_add_iff' (f:=fun n:ℕ=>x^(n+1)/(n+1:ℝ)) 1).mpr h
      exact hh
    convert hh using 1
    · funext n
      rw [show n+1+1=n+2 by omega]
      push_cast
      ring
    · simp
  have h2:=h1.mul_left x⁻¹
  have h3:=h.sub h2
  convert h3 using 1
  · funext n
    unfold gramWt
    rw [show n+2=n+1+1 by omega,pow_succ]
    field_simp [hx.ne']
    ring
  · unfold gramG
    field_simp [hx.ne']
    ring

theorem gramTerm_hasSum {x y:ℝ} (hx:0<x) (hx':x<1) (hy:0<y) (hy':y<1):
    HasSum (gramTerm x y) (gramK x y):=by
  have hxy:0<x*y:=mul_pos hx hy
  have hxy':x*y<1:=by nlinarith [mul_pos (sub_pos.mpr hx') hy]
  have hh:=((gramWt_hasSum.sub (gram_pow_hasSum hx hx')).sub (gram_pow_hasSum hy hy')).add (gram_pow_hasSum hxy hxy')
  convert hh using 1
  · funext n
    unfold gramTerm
    rw [mul_pow]
    ring
  · unfold gramK
    ring

theorem gramK_nonneg {x y:ℝ} (hx:0<x) (hx':x<1) (hy:0<y) (hy':y<1):
    0≤gramK x y:=by
  apply (gramTerm_hasSum hx hx' hy hy').nonneg
  intro i
  unfold gramTerm gramWt
  have h1:x^(i+1)≤1:=pow_le_one₀ hx.le hx'.le
  have h2:y^(i+1)≤1:=pow_le_one₀ hy.le hy'.le
  positivity

theorem gramK_sq_le {x y:ℝ} (hx:0<x) (hx':x<1) (hy:0<y) (hy':y<1):
    gramK x y^2≤gramK x x*gramK y y:=by
  have ha:∀ n:ℕ,(∑ i∈Finset.range n,gramTerm x y i)^2≤
      (∑ i∈Finset.range n,gramTerm x x i)*(∑ i∈Finset.range n,gramTerm y y i):=by
    intro n
    let f:ℕ→ℝ:=fun i=>Real.sqrt (gramWt i)*(1-x^(i+1))
    let g:ℕ→ℝ:=fun i=>Real.sqrt (gramWt i)*(1-y^(i+1))
    have h1:∀i, f i*g i=gramTerm x y i:=by
      intro i
      have hp:0≤gramWt i:=by unfold gramWt;positivity
      have hs:=Real.sq_sqrt hp
      dsimp [f,g,gramTerm]
      nlinarith [congrArg (fun z=>z*(1-x^(i+1))*(1-y^(i+1))) hs]
    have h2:∀i,f i^2=gramTerm x x i:=by
      intro i
      have hp:0≤gramWt i:=by unfold gramWt;positivity
      have hs:=Real.sq_sqrt hp
      dsimp [f,gramTerm]
      rw [mul_pow,hs]
      ring
    have h3:∀i,g i^2=gramTerm y y i:=by
      intro i
      have hp:0≤gramWt i:=by unfold gramWt;positivity
      have hs:=Real.sq_sqrt hp
      dsimp [g,gramTerm]
      rw [mul_pow,hs]
      ring
    simpa only [h1,h2,h3] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g
  exact le_of_tendsto_of_tendsto'
    ((gramTerm_hasSum hx hx' hy hy').tendsto_sum_nat.pow 2)
    ((gramTerm_hasSum hx hx' hx hx').tendsto_sum_nat.mul
      (gramTerm_hasSum hy hy' hy hy').tendsto_sum_nat) ha

theorem entropyDefect_eq_gram {x y:ℝ} (hx:0<x) (hy:0<y):
    entropyDefect x y=x*y*gramK x y:=by
  unfold entropyDefect gramK gramG Real.binEntropy
  simp only [Real.log_inv,Real.log_mul hx.ne' hy.ne']
  field_simp [hx.ne',hy.ne']
  ring

/-- Diagonal Gram defect is nonnegative on the entire scalar interval. -/
theorem entropyJ_nonneg {x:ℝ} (hx:0≤x) (hx':x≤1):0≤entropyJ x:=by
  rcases hx.eq_or_lt with hx|hx
  · subst x;simp [entropyJ]
  rcases hx'.eq_or_lt with hx'|hx'
  · subst x;simp [entropyJ]
  have h:=entropyDefect_eq_gram hx hx
  unfold entropyDefect at h
  unfold entropyJ
  have hk:=gramK_nonneg hx hx' hx hx'
  nlinarith [mul_nonneg (mul_nonneg hx.le hx.le) hk]

/-- The exact PSD Gram-kernel entropy defect inequality on [0,1]^2. -/
theorem entropyDefect_le {x y:ℝ} (hx:0≤x) (hx':x≤1) (hy:0≤y) (hy':y≤1):
    entropyDefect x y≤2*Real.sqrt (entropyJ x)*Real.sqrt (entropyJ y):=by
  rcases hx.eq_or_lt with hx|hx
  · subst x;simp [entropyDefect,entropyJ]
  rcases hx'.eq_or_lt with hx'|hx'
  · subst x;simp [entropyDefect,entropyJ]
  rcases hy.eq_or_lt with hy|hy
  · subst y;simp [entropyDefect,entropyJ]
  rcases hy'.eq_or_lt with hy'|hy'
  · subst y;simp [entropyDefect,entropyJ]
  have hxx:=entropyDefect_eq_gram hx hx
  have hyy:=entropyDefect_eq_gram hy hy
  have hxy:=entropyDefect_eq_gram hx hy
  have hjx:2*entropyJ x=x*x*gramK x x:=by unfold entropyDefect at hxx;unfold entropyJ;linarith
  have hjy:2*entropyJ y=y*y*gramK y y:=by unfold entropyDefect at hyy;unfold entropyJ;linarith
  have hsq:=gramK_sq_le hx hx' hy hy'
  have hh:=mul_le_mul_of_nonneg_left hsq (sq_nonneg (x*y))
  have hsq2:(entropyDefect x y)^2≤4*(entropyJ x)*(entropyJ y):=by
    rw [hxy]
    calc
      (x*y*gramK x y)^2=(x*y)^2*gramK x y^2:=by ring
      _≤(x*y)^2*(gramK x x*gramK y y):=hh
      _=(2*entropyJ x)*(2*entropyJ y):=by rw [hjx,hjy];ring
      _=_:=by ring
  have hp:0≤2*Real.sqrt (entropyJ x)*Real.sqrt (entropyJ y):=by positivity
  have hjx':=Real.sq_sqrt (entropyJ_nonneg hx.le hx'.le)
  have hjy':=Real.sq_sqrt (entropyJ_nonneg hy.le hy'.le)
  have hr:(2*Real.sqrt (entropyJ x)*Real.sqrt (entropyJ y))^2=4*entropyJ x*entropyJ y:=by
    rw [mul_pow,mul_pow,hjx',hjy'];ring
  rw [←hr] at hsq2
  by_contra hn
  have hlt:=lt_of_not_ge hn
  nlinarith [sq_nonneg (entropyDefect x y),mul_pos (sub_pos.mpr hlt) (by linarith : 0<entropyDefect x y+2*Real.sqrt (entropyJ x)*Real.sqrt (entropyJ y))]

#print axioms gramK_sq_le
#print axioms entropyJ_nonneg
#print axioms entropyDefect_le
end FranklEntropy
