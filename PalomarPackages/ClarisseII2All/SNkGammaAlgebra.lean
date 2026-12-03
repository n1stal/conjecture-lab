module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Polynomial Finset
open scoped BigOperators Polynomial
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 650000
variable {K:Type*}[DecidableEq K]
def elementary(s:Finset K)(l:K→ℝ)(k:ℕ):ℝ:=
  ∑ t∈s.powersetCard k,∏ i∈t,l i
def gamma(k:ℕ)(s:Finset K)(l:K→ℝ):Prop:=
  ∀j≤k,0≤elementary s l j
def epoly(s:Finset K)(l:K→ℝ):ℝ[X]:=
  ∏i∈s,(1+C (l i)*X)
def ppoly(s:Finset K)(l:K→ℝ):ℝ[X]:=
  ∏i∈s,(X+C (l i))
theorem ppoly_coeff (s:Finset K)(l:K→ℝ){j:ℕ}(h:j≤s.card):
    (ppoly s l).coeff (s.card-j)=elementary s l j:=by
  unfold ppoly elementary
  rw [Finset.prod_X_add_C_coeff s l (Nat.sub_le _ _),show s.card-(s.card-j)=j by omega]
theorem epoly_expand (s:Finset K)(l:K→ℝ):
    epoly s l=∑t∈s.powerset,C (∏i∈t,l i)*X^t.card:=by
  unfold epoly
  simp_rw [add_comm (1:ℝ[X])]
  rw [Finset.prod_add]
  apply sum_congr rfl;intro t _
  rw [Finset.prod_const_one,mul_one,Finset.prod_mul_distrib,←map_prod,Finset.prod_const]
theorem epoly_coeff (s:Finset K)(l:K→ℝ)(j:ℕ):
    (epoly s l).coeff j=elementary s l j:=by
  rw [epoly_expand]
  unfold elementary
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter,Finset.sum_filter]
  apply sum_congr rfl;intro t _
  by_cases h:t.card=j
  · simp [h]
  · simp [h,Ne.symm h]
theorem elementary_zero (s:Finset K)(l:K→ℝ):elementary s l 0=1:=by
  simp [elementary,Finset.powersetCard_zero]
theorem elementary_scale (s:Finset K)(l:K→ℝ)(a:ℝ)(j:ℕ):
    elementary s (fun i=>a*l i) j=a^j*elementary s l j:=by
  unfold elementary
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro t ht
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp ht).2]
theorem gamma_scale {k:ℕ}{s:Finset K}{l:K→ℝ}(h:gamma k s l)(a:ℝ)(ha:0≤a):
    gamma k s (fun i=>a*l i):=by
  intro j hj
  rw [elementary_scale]
  exact mul_nonneg (pow_nonneg ha _) (h _ hj)
theorem epoly_erase (s:Finset K)(l:K→ℝ){i:K}(hi:i∈s):
    epoly s l=(1+C (l i)*X)*epoly (s.erase i) l:=by
  unfold epoly
  exact (Finset.mul_prod_erase s _ hi).symm
theorem ppoly_erase (s:Finset K)(l:K→ℝ){i:K}(hi:i∈s):
    ppoly s l=(X+C (l i))*ppoly (s.erase i) l:=by
  unfold ppoly
  exact (Finset.mul_prod_erase s _ hi).symm
theorem gamma_zero_erase {k:ℕ}{s:Finset K}{l:K→ℝ}{i:K}(hi:i∈s)(hl:l i=0):
    gamma k s l↔gamma k (s.erase i) l:=by
  have eq:epoly s l=epoly (s.erase i) l:=by rw [epoly_erase _ _ hi,hl];simp
  unfold gamma
  simp_rw [←epoly_coeff,eq]
theorem epoly_derivative (s:Finset K)(l:K→ℝ):
    (epoly s l).derivative=∑i∈s,C (l i)*epoly (s.erase i) l:=by
  unfold epoly
  rw [derivative_prod_finset]
  apply sum_congr rfl;intro i _
  simp only [map_add,derivative_one,derivative_C_mul_X,zero_add]
  exact mul_comm _ _
/-- Exact first logarithmic-derivative identity, written polynomially. -/
theorem epoly_first_identity (s:Finset K)(l:K→ℝ):
    (epoly s l).derivative =
      C (∑i∈s,l i)*epoly s l -
       X*(∑i∈s,C ((l i)^2)*epoly (s.erase i) l):=by
  rw [epoly_derivative]
  calc
    _=∑i∈s,(C (l i)*epoly s l-X*C ((l i)^2)*epoly (s.erase i) l):=by
      apply sum_congr rfl;intro i hi
      rw [epoly_erase s l hi,map_pow]
      ring
    _=_:=by
      rw [sum_sub_distrib,←sum_mul,←map_sum]
      congr 1
      simp only [mul_assoc,←Finset.mul_sum]
theorem elementary_one (s:Finset K)(l:K→ℝ):
    elementary s l 1=∑i∈s,l i:=by
  have eq:=congrArg (fun p:ℝ[X]=>p.coeff 0) (epoly_first_identity s l)
  simp only [coeff_derivative,coeff_sub,coeff_C_mul,coeff_X_mul_zero,epoly_coeff,elementary_zero] at eq
  simpa using eq
theorem elementary_two (s:Finset K)(l:K→ℝ):
    2*elementary s l 2=(∑i∈s,l i)^2-∑i∈s,l i^2:=by
  have eq:=congrArg (fun p:ℝ[X]=>p.coeff 1) (epoly_first_identity s l)
  simp only [coeff_derivative,coeff_sub,coeff_C_mul,coeff_X_mul,finsetSum_coeff,
    epoly_coeff,elementary_zero,elementary_one,mul_one] at eq
  norm_num at eq
  linarith [eq]
/-- The crucial coefficient recurrence uses sum l=sum l². -/
theorem epoly_balanced_identity (s:Finset K)(l:K→ℝ)
    (h:(∑i∈s,l i)=∑i∈s,l i^2):
    (1+X)*(epoly s l).derivative =
      C (∑i∈s,l i)*epoly s l -
       X^2*(∑i∈s,C ((l i)^2*(1-l i))*epoly (s.erase i) l):=by
  rw [epoly_derivative,Finset.mul_sum]
  calc
    _=∑i∈s,(C (l i)*epoly s l+
       X*C (l i-l i^2)*epoly s l-X^2*C ((l i)^2*(1-l i))*epoly (s.erase i) l):=by
      apply sum_congr rfl;intro i hi
      rw [epoly_erase s l hi]
      simp only [map_sub,map_pow,map_mul,map_one]
      ring
    _=_:=by
      rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←map_sum]
      simp only [mul_assoc (X:ℝ[X]),←Finset.mul_sum]
      rw [←sum_mul,←map_sum,sum_sub_distrib,h,sub_self,map_zero,zero_mul,mul_zero,add_zero]
      rw [Finset.mul_sum]
      simp only [mul_assoc]
theorem balanced_coefficients (s:Finset K)(l:K→ℝ)(n:ℕ)
    (h:(∑i∈s,l i)=∑i∈s,l i^2):
    ((n+3:ℕ):ℝ)*elementary s l (n+3)=
      ((∑i∈s,l i)-((n+2:ℕ):ℝ))*elementary s l (n+2)-
       ∑i∈s,(l i)^2*(1-l i)*elementary (s.erase i) l n:=by
  have eq:=congrArg (fun p:ℝ[X]=>p.coeff (n+2)) (epoly_balanced_identity s l h)
  simp only [add_mul,one_mul,coeff_add,coeff_X_mul,coeff_derivative,coeff_sub,coeff_C_mul,
    pow_two,mul_assoc,finsetSum_coeff,epoly_coeff] at eq
  rw [show n+2+1=n+3 by omega,show n+1+1=n+2 by omega] at eq
  push_cast at eq ⊢
  simp only [pow_two,mul_assoc]
  linarith only [eq]
#print axioms balanced_coefficients
end
end SchmidtTwo
