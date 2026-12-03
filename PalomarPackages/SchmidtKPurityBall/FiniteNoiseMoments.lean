module
public import FiniteMomentCore
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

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
set_option maxHeartbeats 800000

def root8:ℂ:=⟨Real.sqrt (1/2),Real.sqrt (1/2)⟩
theorem root8_sq:root8^2=Complex.I:=by
  have h:=Real.sq_sqrt (show 0≤(1/2:ℝ) by norm_num)
  apply Complex.ext
  · simp only [pow_two,root8,Complex.mul_re,Complex.I_re]
    ring
  · simp only [pow_two,root8,Complex.mul_im,Complex.I_im]
    nlinarith only [h]

theorem root8_normSq:normSq root8=1:=by
  simp [root8,←pow_two]
  nlinarith only [Real.sq_sqrt (show 0≤(1/2:ℝ) by norm_num)]

theorem root8_four:root8^4=-1:=by
  rw [show 4=2*2 by decide,pow_mul,root8_sq,Complex.I_sq]

theorem root8_eight:root8^8=1:=by
  rw [show 8=4*2 by decide,pow_mul,root8_four]
  norm_num

theorem root8_nonone (n:ℕ)(hn:0<n)(h4:n≤4):root8^n≠1:=by
  intro h
  have Ione:Complex.I≠1:=by intro e;have e':=congrArg Complex.im e;norm_num at e'
  interval_cases n
  · have e:root8=1:=by simpa using h
    have t:=root8_sq
    rw [e,one_pow] at t
    exact Ione t.symm
  · rw [root8_sq] at h
    exact Ione h
  · have e:root8^4=root8:=by rw [show 4=3+1 by decide,pow_add,h,pow_one,one_mul]
    rw [root8_four] at e
    have t:=root8_sq
    rw [←e] at t
    norm_num at t
    exact Ione t.symm
  · rw [root8_four] at h
    norm_num at h

def phase8 (i:Fin 8):ℂ:=root8^i.val
theorem phase8_mul_conj (i:Fin 8):phase8 i*conj (phase8 i)=1:=by
  rw [Complex.mul_conj]
  unfold phase8
  rw [map_pow,root8_normSq,one_pow,Complex.ofReal_one]

theorem expect_conj {Ω:Type*}[Fintype Ω](f:Ω→ℂ):
    conj (𝔼 x,f x)=𝔼 x,conj (f x):=by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [map_div₀,map_sum,map_natCast]

theorem phase8_pow_expect (n:ℕ)(hn:0<n)(h4:n≤4):
    (𝔼 i:Fin 8,(phase8 i)^n)=0:=by
  rw [Fintype.expect_eq_sum_div_card]
  have e:(∑i:Fin 8,(phase8 i)^n)=∑i:Fin 8,(root8^n)^i.val:=by
    apply sum_congr rfl
    intro i _
    rw [phase8,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [e]
  let z:=root8^n
  change (∑i:Fin 8,z^i.val)/(Fintype.card (Fin 8):ℂ)=0
  have hzn:z≠1:=root8_nonone n hn h4
  have hz:z^8=1:=by unfold z;rw [←pow_mul,Nat.mul_comm,pow_mul,root8_eight,one_pow]
  have geom:(∑i:Fin 8,z^i.val)*(z-1)=z^8-1:=by
    norm_num [Fin.sum_univ_succ]
    ring
  rw [hz,sub_self] at geom
  have s:(∑i:Fin 8,z^i.val)=0:=(mul_eq_zero.mp geom).resolve_right (sub_ne_zero.mpr hzn)
  rw [s,zero_div]

theorem phase8_mixed_expect (a b:ℕ)(ha:a≤4)(hb:b≤4):
    (𝔼 i:Fin 8,(phase8 i)^a*(conj (phase8 i))^b)=if a=b then (1:ℂ) else 0:=by
  by_cases h:a=b
  · subst b
    simp only [ite_true,←mul_pow,phase8_mul_conj,one_pow,Fintype.expect_const]
  have hh:a≠b:=h
  rw [ite_eq_right hh]
  rcases le_total b a with hba|hab
  · have p(i:Fin 8):(phase8 i)^a*(conj (phase8 i))^b=(phase8 i)^(a-b):=by
      conv_lhs => rw [show a=a-b+b by omega,pow_add,mul_assoc,←mul_pow,phase8_mul_conj,one_pow,mul_one]
    simp_rw [p]
    exact phase8_pow_expect _ (by omega) (by omega)
  · have p(i:Fin 8):(phase8 i)^a*(conj (phase8 i))^b=conj ((phase8 i)^(b-a)):=by
      conv_lhs => rw [show b=b-a+a by omega,pow_add]
      rw [map_pow]
      calc
        _=(conj (phase8 i))^(b-a)*((phase8 i)^a*(conj (phase8 i))^a):=by ring
        _=_:=by rw [←mul_pow,phase8_mul_conj,one_pow,mul_one]
    simp_rw [p]
    rw [←expect_conj,phase8_pow_expect _ (by omega) (by omega),map_zero]

def RadiusAtom:=Fin 6
def NoiseAtom:=Fin 6 × Fin 8
def radiusSq (i:Fin 6):ℝ:=if i.val<2 then 0 else if i.val<5 then 1 else 3
theorem radiusSq_nonneg (i:Fin 6):0≤radiusSq i:=by unfold radiusSq;split_ifs <;> norm_num

def noise (x:Fin 6 × Fin 8):ℂ:=(Real.sqrt (radiusSq x.1):ℂ)*phase8 x.2

theorem noise_normSq (x:Fin 6×Fin 8):normSq (noise x)=radiusSq x.1:=by
  unfold noise
  rw [normSq_mul,normSq_ofReal,←pow_two,Real.sq_sqrt (radiusSq_nonneg _)]
  have e:=congrArg Complex.re (phase8_mul_conj x.2)
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.one_re] at e
  rw [e,mul_one]

theorem radiusSq_moment1:(𝔼 i:Fin 6,radiusSq i)=1:=by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [radiusSq,Fin.sum_univ_succ]
theorem radiusSq_moment2:(𝔼 i:Fin 6,(radiusSq i)^2)=2:=by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [radiusSq,Fin.sum_univ_succ]
theorem radiusSq_moment3:(𝔼 i:Fin 6,(radiusSq i)^3)=5:=by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [radiusSq,Fin.sum_univ_succ]
theorem radiusSq_moment4:(𝔼 i:Fin 6,(radiusSq i)^4)=14:=by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [radiusSq,Fin.sum_univ_succ]

theorem expect_prod_complex {A B:Type*}[Fintype A][Fintype B](f:A×B→ℂ):
    (𝔼 x,f x)=𝔼 a,𝔼 b,f (a,b):=by
  rw [←Finset.univ_product_univ,Finset.expect_product]

theorem noise_mixed_expect (a b:ℕ)(ha:a≤2)(hb:b≤2):
    (𝔼 i:Fin 6×Fin 8,(noise i)^a*(conj (noise i))^b)=
      if a=b then (if a=2 then 2 else 1:ℂ) else 0:=by
  rw [expect_prod_complex]
  have e(x:Fin 6)(i:Fin 8):(noise (x,i))^a*(conj (noise (x,i)))^b=
       (Real.sqrt (radiusSq x):ℂ)^(a+b)*((phase8 i)^a*(conj (phase8 i))^b):=by
    simp only [noise,map_mul,Complex.conj_ofReal,mul_pow,pow_add]
    ring
  simp_rw [e,←Finset.mul_expect,phase8_mixed_expect a b (by omega) (by omega)]
  by_cases h:a=b
  · subst b
    simp only [ite_true,mul_one]
    interval_cases a
    · simp
    · have p(x:Fin 6):(Real.sqrt (radiusSq x):ℂ)^(1+1)=((radiusSq x):ℂ):=by
        norm_num
        rw [←Complex.ofReal_pow,Real.sq_sqrt (radiusSq_nonneg _)]
      simp_rw [p,←expect_ofReal,radiusSq_moment1,Complex.ofReal_one]
      norm_num
    · have p(x:Fin 6):(Real.sqrt (radiusSq x):ℂ)^(2+2)=((radiusSq x)^2:ℝ):=by
        rw [show 2+2=2*2 by decide,pow_mul,←Complex.ofReal_pow,Real.sq_sqrt (radiusSq_nonneg _),←Complex.ofReal_pow]
      simp_rw [p,←expect_ofReal,radiusSq_moment2]
      norm_num
  · rw [ite_eq_right h]
    simp [h]

#print axioms phase8_mixed_expect
#print axioms noise_mixed_expect
end
end SchmidtCollar
