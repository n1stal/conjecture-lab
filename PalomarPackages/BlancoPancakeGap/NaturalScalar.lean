module

public import NaturalNormalized

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix Complex
noncomputable section
set_option maxHeartbeats 1200000

def realNorm {n:ℕ}(x:Fin n→ℝ):ℝ:=∑ i,(x i)^2
def realWeight {n:ℕ}(x:Fin n→ℝ):ℝ:=∑ i,(i.val+ 1:ℝ)*(x i)^2
def realMoment {n:ℕ}(x:Fin n→ℝ):ℝ:=∑ i,(i.val+ 1:ℝ)*x i
def weightSum (n:ℕ):ℝ:=∑ i:Fin n,(i.val+ 1:ℝ)
def harmonic (n:ℕ):ℝ:=∑ i:Fin n,1/(i.val+ 1:ℝ)

def thresholdSum {n:ℕ}(x:Fin n→ℝ)(i:Fin n):ℝ:=
  ∑ j:Fin n,if n-1≤ i.val+ j.val then x j else 0
def realEnergy {n:ℕ}(x:Fin n→ℝ):ℝ:=
  ∑ i:Fin n,((i.val+ 1:ℝ)*(x i)^2+ x i*thresholdSum x i)

theorem naturalNorm_real {n:ℕ}(x:Fin n→ℝ):
    naturalNorm (fun i=>(x i:ℂ))=realNorm x:=by
  rw [naturalNorm_eq_norm_sq,realNorm]
  apply sum_congr rfl
  intro i _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem weightedNorm_real {n:ℕ}(x:Fin n→ℝ):
    weightedNorm (fun i=>(x i:ℂ))=realWeight x:=by
  unfold weightedNorm realWeight
  apply sum_congr rfl
  intro i _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem energy_real {n:ℕ}(x:Fin n→ℝ):
    naturalEnergy (-1) (fun i=>(x i:ℂ))=realEnergy x:=by
  unfold naturalEnergy naturalMat realEnergy thresholdSum
  simp only [Complex.re_sum,Complex.mul_re,Complex.conj_ofReal,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,Complex.sub_re,zero_mul,mul_zero,sub_zero,neg_mul,sub_neg_eq_add]
  apply sum_congr rfl
  intro i _
  simp only [apply_ite,Complex.ofReal_re,Complex.zero_re,Nat.cast_add,Nat.cast_one]
  ring

theorem real_half {n:ℕ}(x:Fin n→ℝ):(1/2:ℝ)*realWeight x≤ realEnergy x:=by
  have hh:=natural_half_weighted (fun i=>(x i:ℂ))
  rw [energy_real,weightedNorm_real] at hh
  exact hh

theorem threshold_const {n:ℕ}(i:Fin n)(c:ℝ):
    thresholdSum (fun _=>c) i=(i.val+ 1:ℝ)*c:=by
  unfold thresholdSum
  have h0:0< n:=by have h:=i.isLt;omega
  let k:Fin n:=⟨0,h0⟩
  have hh:=tail_hockey i k
  simp only [k,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add] at hh
  rw [Nat.choose_one_right] at hh
  have hc:∑ j:Fin n,(if n-1≤ i.val+ j.val then (1:ℝ) else 0)=(i.val+ 1:ℝ):=by
    exact_mod_cast hh
  rw [←hc,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem threshold_shift {n:ℕ}(x:Fin n→ℝ)(c:ℝ)(i:Fin n):
    thresholdSum (fun j=>x j-c) i=thresholdSum x i-(i.val+ 1:ℝ)*c:=by
  rw [←threshold_const i c]
  unfold thresholdSum
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem threshold_total {n:ℕ}(x:Fin n→ℝ):
    ∑i,thresholdSum x i=realMoment x:=by
  unfold thresholdSum realMoment
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [Nat.add_comm _ j.val]
  exact threshold_const j (x j)

theorem realWeight_shift {n:ℕ}(x:Fin n→ℝ)(c:ℝ):
    realWeight (fun i=>x i-c)=realWeight x-2*c*realMoment x+ c^2*weightSum n:=by
  unfold realWeight realMoment weightSum
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem realEnergy_shift {n:ℕ}(x:Fin n→ℝ)(c:ℝ):
    realEnergy (fun i=>x i-c)=realEnergy x-4*c*realMoment x+ 2*c^2*weightSum n:=by
  have hexp:realEnergy (fun i=>x i-c)=∑ i:Fin n,
      (((i.val+1:ℝ)*x i^2+x i*thresholdSum x i) - 3*c*((i.val+1:ℝ)*x i) -
      c*thresholdSum x i + 2*c^2*(i.val+1:ℝ)):=by
    unfold realEnergy
    simp_rw [threshold_shift]
    apply sum_congr rfl
    intro i _
    ring
  rw [hexp,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ←mul_sum,←mul_sum,←mul_sum,threshold_total]
  change realEnergy x-3*c*realMoment x-c*realMoment x+2*c^2*weightSum n=_
  ring

theorem weightSum_eq (n:ℕ):weightSum n=(n:ℝ)*(n+ 1:ℝ)/2:=by
  unfold weightSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring

theorem realEnergy_dual_bound {l:ℕ}(x:Fin l→ℝ)(b:ℝ):
    -(2*harmonic l-3*(l:ℝ)/(l+ 1:ℝ))*b^2≤
      realEnergy x+ 2*b*∑ i,x i:=by
  let c:ℝ := -b/(l+ 1:ℝ)
  have h:=real_half (fun i=>x i-c)
  rw [realEnergy_shift,realWeight_shift] at h
  have hs:0≤∑ i:Fin l,(1/2:ℝ)*(i.val+ 1:ℝ)*(x i+ 2*b/(i.val+ 1:ℝ)+ 3*c)^2:=by
    positivity
  have hsum:∑ i:Fin l,(1/2:ℝ)*(i.val+ 1:ℝ)*(x i+ 2*b/(i.val+ 1:ℝ)+ 3*c)^2=
      (1/2:ℝ)*realWeight x + 2*b*∑ i,x i + 3*c*realMoment x+
      2*b^2*harmonic l + 6*b*c*(l:ℝ)+(9/2:ℝ)*c^2*weightSum l:=by
    unfold realWeight realMoment harmonic weightSum
    rw [mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    have hconst:∑_i:Fin l,6*b*c=6*b*c*(l:ℝ):=by simp [mul_comm]
    rw [←hconst,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi:(i.val+ 1:ℝ)≠0:=by positivity
    field_simp
    ring
  rw [hsum] at hs
  have hW:=weightSum_eq l
  have hconst:6*b*c*(l:ℝ)+ 6*c^2*weightSum l = -3*(l:ℝ)/(l+ 1:ℝ)*b^2:=by
    rw [hW]
    unfold c
    have hl:(l+ 1:ℝ)≠0:=by positivity
    field_simp
    ring
  have hdual:0≤realEnergy x+2*b*∑ i,x i+2*b^2*harmonic l+
      (6*b*c*(l:ℝ)+6*c^2*weightSum l):=by nlinarith only [h,hs]
  rw [hconst] at hdual
  apply le_of_sub_nonneg
  convert hdual using 1; ring

#print axioms realEnergy_dual_bound
end
end Pancake
