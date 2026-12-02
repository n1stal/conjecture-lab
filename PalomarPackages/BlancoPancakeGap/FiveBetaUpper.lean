module

public import FiveBetaData

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section

def beta5 (n:ℕ):ℝ:=min (naturalBeta n a5) (naturalBeta n (-b5))

def witnessValue (n:ℕ) (i:Fin n):ℤ:=(betaWitness n).getD i.val 0

def witnessN (n:ℕ):ℤ:=∑i:Fin n,(witnessValue n i)^2

def witnessD (n:ℕ):ℤ:=∑i:Fin n,((i.val+1:ℕ):ℤ)*(witnessValue n i)^2

def witnessH (n:ℕ):ℤ:=
  ∑i:Fin n,∑j:Fin n,if n-1≤ i.val+j.val then witnessValue n i*witnessValue n j else 0

def witnessOK (n:ℕ):Prop:=
  0<witnessN n∧
  (100000000:ℤ)*witnessD n+max (80901700*witnessH n) (80901699*witnessH n)<
      (betaUpperN n:ℤ)*witnessN n

theorem witnessOK_all (n:ℕ) (hn:2≤n) (hN:n≤30):witnessOK n:=by
  interval_cases n <;> unfold witnessOK <;> decide +kernel

theorem betaWitness_norm (n:ℕ):naturalNorm (fun i:Fin n=>(witnessValue n i:ℂ))=(witnessN n:ℝ):=by
  rw[naturalNorm_eq_norm_sq]
  unfold witnessN
  push_cast
  apply sum_congr rfl
  intro i hi
  simp[Complex.normSq_apply]

theorem betaWitness_energy (n:ℕ):
    naturalEnergy (-b5) (fun i:Fin n=>(witnessValue n i:ℂ))=
      (witnessD n:ℝ)+b5*(witnessH n:ℝ):=by
  unfold naturalEnergy naturalMat witnessD witnessH
  push_cast
  simp only[Complex.re_sum]
  simp_rw[mul_sum]
  rw[←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only[Complex.mul_re,Complex.sub_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.intCast_re,Complex.intCast_im,Complex.natCast_re,Complex.natCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,neg_zero,Complex.re_sum,Complex.im_sum]
  simp only[apply_ite,Complex.intCast_re,Complex.intCast_im,Complex.zero_re,Complex.zero_im,
    ite_self,sum_const_zero,zero_mul,sub_zero,add_zero,neg_mul,sub_neg_eq_add]
  simp only [Complex.add_re,Complex.one_re,Complex.natCast_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,sub_zero]
  rw[mul_sub,mul_sum,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j hj
    split_ifs <;> ring

theorem beta5_neg_upper_table (n:ℕ) (hn:2≤n) (hN:n≤30):
    naturalBeta n (-b5) < (betaUpperN n:ℝ)/100000000:=by
  let v:Fin n→ℂ:=fun i=>witnessValue n i
  have h:=witnessOK_all n hn hN
  unfold witnessOK at h
  have hNorm:0<naturalNorm v:=by
    unfold v
    rw[betaWitness_norm]
    exact_mod_cast h.1
  have hv:v≠0:=by intro he;rw[he] at hNorm;simp[naturalNorm] at hNorm
  have hB:=naturalBeta_le_trial (-b5) v hv
  apply lt_of_le_of_lt hB
  apply (div_lt_iff₀ hNorm).mpr
  unfold v
  rw[betaWitness_norm,betaWitness_energy]
  have h1:(100000000:ℝ)*(witnessD n:ℝ)+
      max ((80901700:ℝ)*(witnessH n:ℝ)) ((80901699:ℝ)*(witnessH n:ℝ))<
      (betaUpperN n:ℝ)*(witnessN n:ℝ):=by exact_mod_cast h.2
  have hbU:b5<80901700/100000000:=by linarith[b5_eq,a5_bounds.2]
  have hbL:80901699/100000000<b5:=by linarith[b5_eq,a5_bounds.1]
  have hh:(100000000:ℝ)*b5*(witnessH n:ℝ)≤
      max (80901700*(witnessH n:ℝ)) (80901699*(witnessH n:ℝ)):=by
    by_cases hz:0≤(witnessH n:ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith:100000000*b5≤80901700) hz) (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      apply mul_le_mul_of_nonpos_right (by linarith:80901699≤100000000*b5) (le_of_not_ge hz)
  linarith

theorem beta5_upper_table (n:ℕ) (hn:2≤n) (hN:n≤30):beta5 n<(betaUpperN n:ℝ)/100000000:=
  (min_le_right _ _).trans_lt (beta5_neg_upper_table n hn hN)

#print axioms beta5_upper_table
end
end Pancake
