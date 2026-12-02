module

public import PancakeFiveLargeScalar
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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def intQuad {n:ℕ}(A:Fin n→Fin n→ℤ)(x:Fin n→ℝ):ℝ:=
  ∑i:Fin n,∑j:Fin n,(A i j:ℝ)*x i*x j

def offInt {n:ℕ}(A:Fin n→Fin n→ℤ)(i j:Fin n):ℤ:=if i=j then 0 else A i j

theorem intQuad_diag_off {n:ℕ}(A:Fin n→Fin n→ℤ)(x:Fin n→ℝ):
    intQuad A x=(∑i:Fin n,(A i i:ℝ)*x i^2)+intQuad (offInt A) x:=by
  unfold intQuad
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h (j:Fin n):(A i j:ℝ)*x i*x j =
      (if j=i then (A i i:ℝ)*x i^2 else 0)+(offInt A i j:ℝ)*x i*x j:=by
    by_cases he:i=j
    · subst j;simp [offInt];ring
    · simp [offInt,he,Ne.symm he]
  simp_rw [h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem intQuad_diagdom {n:ℕ}(A:Fin n→Fin n→ℤ)(hs:∀i j,A i j=A j i)
    (hd:∀i,∑j:Fin n,|offInt A i j|≤ A i i)(x:Fin n→ℝ):0≤ intQuad A x:=by
  have hOff(i j:Fin n):offInt A i j=offInt A j i:=by
    unfold offInt
    by_cases he:i=j
    · subst j;simp
    · simp [he,Ne.symm he,hs i j]
  have hM(i j:Fin n):-(|(offInt A i j:ℝ)|)*((x i)^2+(x j)^2)/2≤(offInt A i j:ℝ)*x i*x j:=by
    have hX:|x i*x j|≤((x i)^2+(x j)^2)/2:=by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+x j),sq_nonneg (x i-x j)]
    have hh:=mul_le_mul_of_nonneg_left hX (abs_nonneg (offInt A i j:ℝ))
    have hb:=neg_abs_le ((offInt A i j:ℝ)*(x i*x j))
    rw [abs_mul] at hb
    nlinarith only [hh,hb]
  let B (i j:Fin n):ℝ:=|(offInt A i j:ℝ)| *(x i)^2
  let C (i j:Fin n):ℝ:=|(offInt A i j:ℝ)| *(x j)^2
  have hBC:(∑i:Fin n,∑j:Fin n,C i j)=∑i:Fin n,∑j:Fin n,B i j:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp [B,C,hOff j i]
  have hSum:(-1/2:ℝ)*((∑i:Fin n,∑j:Fin n,B i j)+(∑i:Fin n,∑j:Fin n,C i j))≤ intQuad (offInt A) x:=by
    unfold intQuad
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro j hj
    unfold B C
    linarith [hM i j]
  rw [hBC] at hSum
  have hD:(∑i:Fin n,∑j:Fin n,B i j)≤∑i:Fin n,(A i i:ℝ)*x i^2:=by
    apply sum_le_sum
    intro i hi
    unfold B
    rw [←sum_mul]
    have hh:(∑j:Fin n,|(offInt A i j:ℝ)|)≤(A i i:ℝ):=by
      exact_mod_cast hd i
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  rw [intQuad_diag_off]
  linarith

def intGramUnweighted {n:ℕ}(G:Fin n→Fin n→ℤ)(i j:Fin n):ℤ:=∑k:Fin n,G k i*G k j

theorem intQuad_gram_nonneg {n:ℕ}(G:Fin n→Fin n→ℤ)(x:Fin n→ℝ):0≤ intQuad (intGramUnweighted G) x:=by
  have he:intQuad (intGramUnweighted G) x=∑k:Fin n,(∑i:Fin n,(G k i:ℝ)*x i)^2:=by
    unfold intQuad intGramUnweighted
    simp_rw [Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm]
    conv_lhs=>arg 2;intro i;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [pow_two,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact sum_nonneg (fun k _=>sq_nonneg _)

def lowerResidual {n:ℕ}(A G:Fin n→Fin n→ℤ)(i j:Fin n):ℤ:=
  1000000000000*A i j-intGramUnweighted G i j

theorem intQuad_residual {n:ℕ}(A G:Fin n→Fin n→ℤ)(x:Fin n→ℝ):
    intQuad (lowerResidual A G) x=(1000000000000:ℝ)*intQuad A x-intQuad (intGramUnweighted G) x:=by
  unfold intQuad lowerResidual
  simp_rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,mul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  ring

theorem approxGram_lower {n:ℕ}(A G:Fin n→Fin n→ℤ)(hs:∀i j,A i j=A j i)
    (hd:∀i,∑j:Fin n,|offInt (lowerResidual A G) i j|≤ lowerResidual A G i i)
    (x:Fin n→ℝ):0≤ intQuad A x:=by
  have hS:∀i j,lowerResidual A G i j=lowerResidual A G j i:=by
    intro i j
    unfold lowerResidual intGramUnweighted
    rw [hs i j]
    congr 1
    apply sum_congr rfl
    intro k hk
    ring
  have h:=intQuad_diagdom (lowerResidual A G) hS hd x
  rw [intQuad_residual] at h
  linarith [intQuad_gram_nonneg G x]

def natLowerInt (n:ℕ)(c:ℤ)(i j:Fin n):ℤ:=
  (if i=j then 100000000*((i.val:ℤ)+1)-(betaLowerN n:ℤ)-(n:ℤ) else 0)-
    c*(if n-1≤ i.val+j.val then 1 else 0)

theorem natLowerInt_symm (n:ℕ)(c:ℤ)(i j:Fin n):natLowerInt n c i j=natLowerInt n c j i:=by
  unfold natLowerInt
  rw [Nat.add_comm i.val j.val]
  by_cases h:i=j
  · subst j;rfl
  · simp [h,Ne.symm h]

theorem natLowerInt_quad {n:ℕ}(c:ℤ)(x:Fin n→ℝ):
    intQuad (natLowerInt n c) x=(100000000:ℝ)*realEnergyC ((c:ℝ)/100000000) x-
      ((betaLowerN n:ℝ)+(n:ℝ))*realNorm x:=by
  unfold intQuad natLowerInt realEnergyC realNorm thresholdSum
  push_cast
  rw [mul_sum,mul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have h (j:Fin n):
    ((if i=j then 100000000*((i.val:ℝ)+1)-(betaLowerN n:ℝ)-(n:ℝ) else 0)-
      (c:ℝ)*(if n-1≤ i.val+j.val then 1 else 0))*x i*x j =
      (if j=i then (100000000*((i.val:ℝ)+1)-(betaLowerN n:ℝ)-(n:ℝ))*x i^2 else 0)-
      (if n-1≤ i.val+j.val then (c:ℝ)*x i*x j else 0):=by
    by_cases he:i=j
    · subst j;split_ifs <;> ring
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
      split_ifs <;> ring
  simp_rw [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have hS:(∑j:Fin n,if n-1≤ i.val+j.val then (c:ℝ)*x i*x j else 0)=
      (c:ℝ)*x i*∑j:Fin n,if n-1≤ i.val+j.val then x j else 0:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hS]
  ring

end
end Pancake
