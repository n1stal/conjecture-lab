module
public import FiniteNoiseMoments
public import FiniteTensorMoment
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 800000
abbrev NoiseΩ:=Fin 6×Fin 8
variable {I Ω:Type*}[Fintype I][DecidableEq I][Fintype Ω]

theorem expect_pi_product (f:I→Ω→ℂ):
    (𝔼 x:(I→Ω),∏i,f i (x i))=∏i,𝔼 x,f i x:=by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,card_univ]

def noiseVec (x:I→NoiseΩ):I→ℂ:=fun i=>noise (x i)

def oneCount (i r:I):ℕ:=if r=i then 1 else 0
def pairCount (i k r:I):ℕ:=oneCount i r+oneCount k r

theorem prod_oneCount (z:I→ℂ)(i:I):(∏r,z r^oneCount i r)=z i:=by
  rw [Finset.prod_eq_single i]
  · simp [oneCount]
  · intro r _ h
    simp [oneCount,h]
  · simp

theorem prod_pairCount (z:I→ℂ)(i k:I):(∏r,z r^pairCount i k r)=z i*z k:=by
  simp only [pairCount,pow_add,Finset.prod_mul_distrib,prod_oneCount]

theorem oneCount_le (i r:I):oneCount i r≤1:=by unfold oneCount;split_ifs <;> omega
theorem pairCount_le (i k r:I):pairCount i k r≤2:=by
  unfold pairCount
  exact Nat.add_le_add (oneCount_le i r) (oneCount_le k r)

theorem noise_iid_second (i j:I):
    (𝔼 x:(I→NoiseΩ),noiseVec x i*conj (noiseVec x j))=
      if i=j then (1:ℂ) else 0:=by
  have e(x:I→NoiseΩ):noiseVec x i*conj (noiseVec x j)=
      ∏r,(noiseVec x r)^oneCount i r*(conj (noiseVec x r))^oneCount j r:=by
    rw [Finset.prod_mul_distrib,prod_oneCount,prod_oneCount]
  simp_rw [e,noiseVec]
  rw [expect_pi_product (fun r u=>(noise u)^oneCount i r*(conj (noise u))^oneCount j r)]
  have z(r:I):(𝔼 u:NoiseΩ,(noise u)^oneCount i r*(conj (noise u))^oneCount j r)=
      if oneCount i r=oneCount j r then (1:ℂ) else 0:=by
    rw [noise_mixed_expect _ _ ((oneCount_le i r).trans (by omega)) ((oneCount_le j r).trans (by omega))]
    simp only [show oneCount i r≠2 by have h:=oneCount_le i r;omega,ite_false]
  simp_rw [z]
  by_cases hij:i=j
  · subst j;simp
  · rw [ite_eq_right hij]
    apply Finset.prod_eq_zero (mem_univ i)
    simp [oneCount,hij]

theorem pairCount_comm (i k r:I):pairCount i k r=pairCount k i r:=by unfold pairCount;omega

theorem pairCount_match {i j k l:I}
    (h:∀r,pairCount i k r=pairCount j l r):
    (i=j ∧ k=l) ∨ (i=l ∧ k=j):=by
  by_cases hij:i=j
  · subst j
    left
    refine ⟨rfl,?_⟩
    by_contra! e
    have hh:=h k
    unfold pairCount at hh
    simp [oneCount,e] at hh
  · have hil:i=l:=by
      by_contra! hl
      have hh:=h i
      unfold pairCount at hh
      simp [oneCount,hij,hl] at hh
    subst l
    right
    refine ⟨rfl,?_⟩
    by_contra! e
    have hh:=h k
    unfold pairCount at hh
    simp [oneCount,e] at hh

theorem pairCount_weight (i k:I):
    (∏r,if pairCount i k r=2 then (2:ℂ) else 1)=if i=k then 2 else 1:=by
  by_cases h:i=k
  · subst k
    rw [ite_eq_left (rfl:i=i),Finset.prod_eq_single i]
    · simp [pairCount,oneCount]
    · intro r _ hr;simp [pairCount,oneCount,hr]
    · simp
  · rw [ite_eq_right h]
    apply Finset.prod_eq_one
    intro r _
    have e:pairCount i k r≠2:=by
      unfold pairCount oneCount
      split_ifs with h1 h2 h2
      · exact (h (h1.symm.trans h2)).elim
      all_goals omega
    simp [e]

theorem wick_product (i j k l:I):
    (∏r,if pairCount i k r=pairCount j l r then
       (if pairCount i k r=2 then (2:ℂ) else 1) else 0)=
      (if i=j ∧ k=l then 1 else 0)+(if i=l ∧ k=j then 1 else 0):=by
  by_cases h:(i=j ∧ k=l) ∨ (i=l ∧ k=j)
  · rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · subst j;subst l
      simp only [ite_true]
      rw [pairCount_weight]
      by_cases e:i=k <;> norm_num [e,eq_comm]
    · subst l;subst j
      simp only [pairCount_comm i k _,ite_true,and_self]
      rw [pairCount_weight]
      by_cases e:i=k <;> norm_num [e,eq_comm]
  · have e:∃r,pairCount i k r≠pairCount j l r:=by
      by_contra! e
      exact h (pairCount_match e)
    obtain ⟨r,hr⟩:=e
    have h1:¬(i=j ∧ k=l):=fun e=>h (Or.inl e)
    have h2:¬(i=l ∧ k=j):=fun e=>h (Or.inr e)
    simp only [ite_eq_right h1,ite_eq_right h2,add_zero]
    exact Finset.prod_eq_zero (mem_univ r) (by simp [hr])

/-- Exact circular complex fourth moment for independent coordinates,
from a bounded-support finite variable, including all coincidences. -/
theorem noise_iid_fourth (i j k l:I):
    (𝔼 x:(I→NoiseΩ),noiseVec x i*conj (noiseVec x j)*noiseVec x k*conj (noiseVec x l))=
      (if i=j ∧ k=l then (1:ℂ) else 0)+(if i=l ∧ k=j then 1 else 0):=by
  have e(x:I→NoiseΩ):noiseVec x i*conj (noiseVec x j)*noiseVec x k*conj (noiseVec x l)=
       ∏r,(noiseVec x r)^pairCount i k r*(conj (noiseVec x r))^pairCount j l r:=by
    rw [Finset.prod_mul_distrib,prod_pairCount,prod_pairCount]
    ring
  simp_rw [e,noiseVec]
  rw [expect_pi_product (fun r u=>(noise u)^pairCount i k r*(conj (noise u))^pairCount j l r)]
  simp_rw [noise_mixed_expect _ _ (pairCount_le _ _ _) (pairCount_le _ _ _)]
  exact wick_product i j k l

#print axioms noise_iid_second
#print axioms noise_iid_fourth
end
end SchmidtCollar
