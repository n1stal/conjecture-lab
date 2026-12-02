module

public import NaturalBounds
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators
open Finset Matrix Polynomial
noncomputable section
set_option maxHeartbeats 1200000

def hockeyBasis (n:ℕ):Matrix (Fin n) (Fin n) ℂ :=
  fun i k=> (Nat.choose i.val k.val:ℂ)

theorem hockeyBasis_det (n:ℕ):(hockeyBasis n).det=1:=by
  have ht:(hockeyBasis n).IsLowerTriangular:=by
    intro i j hij
    change (Nat.choose i.val j.val:ℂ)=0
    rw [Nat.choose_eq_zero_of_lt (show i.val<j.val from hij),Nat.cast_zero]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [hockeyBasis]

theorem reverse_basis_span {n:ℕ}(x:Fin n→ℂ):
    ∃a:Fin n→ℂ,∀i,x i=∑k,a k * (Nat.choose (n-1-i.val) k.val:ℂ):=by
  have hu:IsUnit (hockeyBasis n):=(Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hockeyBasis_det];exact isUnit_one)
  obtain ⟨a,ha⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i=>x i.rev)
  refine ⟨a,?_⟩
  intro i
  have hh:=congrFun ha i.rev
  simp only [Fin.rev_rev,Matrix.mulVec,dotProduct,hockeyBasis,Fin.val_rev] at hh
  rw [←hh]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  simp [Nat.sub_sub,Nat.add_comm]

theorem hockey_sum (i k:ℕ):∑ j∈range (i+ 1),j.choose k=(i+ 1).choose (k+ 1):=by
  induction i with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1<k+1+1 by omega)]
  | succ i ih => rw [sum_range_succ,ih];simpa [Nat.add_comm] using (Nat.choose_succ_succ (i+1) k).symm

theorem hockey_mul (i k:ℕ):(i+ 1)*(i.choose k)=(k+ 1)*((i+ 1).choose (k+ 1)):=by
  rw [Nat.add_one_mul_choose_eq,Nat.mul_comm]

theorem tail_hockey {n:ℕ}(i k:Fin n):
    ∑ j:Fin n, (if n-1≤ i.val+ j.val then (Nat.choose (n-1-j.val) k.val:ℂ) else 0) =
      ((i.val+ 1).choose (k.val+ 1):ℂ) :=by
  rw [←Finset.sum_filter]
  rw [←Nat.cast_sum]
  have hsum:(∑ j∈(univ.filter fun j:Fin n=>n-1≤ i.val+ j.val),(n-1-j.val).choose k.val)=
      ∑ j∈range (i.val+ 1),j.choose k.val:=by
    apply Finset.sum_bij (fun j _=>n-1-j.val)
    · intro j hj
      have hh: n-1≤ i.val+ j.val:=(mem_filter.mp hj).2
      simp only [mem_range]
      have hj':=j.isLt
      have hi:=i.isLt
      omega
    · intro j hj j' hj' he
      have hj1:=j.isLt
      have hj2:=j'.isLt
      apply Fin.ext
      omega
    · intro y hy
      have hy':=mem_range.mp hy
      have hi:=i.isLt
      let j:Fin n:=⟨n-1-y,by omega⟩
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · dsimp [j];omega
      · dsimp [j];omega
    · intro j hj
      rfl
  rw [hsum,hockey_sum]

def bPoly (k:ℕ):Polynomial ℂ := Ring.choose X k

theorem bPoly_eval (k i:ℕ):(bPoly k).eval (i:ℂ)=(i.choose k:ℂ):=by
  change evalRingHom (i:ℂ) (Ring.choose (X:ℂ[X]) k)=_
  rw [Ring.map_choose]
  simp [Ring.choose_natCast]

theorem bPoly_step (k:ℕ):
    C ((k+ 1:ℕ):ℂ)*bPoly (k+ 1)=bPoly k*(X-C (k:ℂ)):=by
  have h := Ring.choose_smul_choose (X:ℂ[X]) (show k≤ k+ 1 by omega)
  rw [Nat.choose_succ_self_right,nsmul_eq_mul,← C_eq_natCast] at h
  simp only [Nat.add_sub_cancel_left,Ring.choose_one_right] at h
  unfold bPoly
  convert h using 2
  simp

theorem bPoly_scaled (k:ℕ):C (k.factorial:ℂ)*bPoly k=descPochhammer ℂ k:=by
  induction k with
  | zero => simp [bPoly]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,map_mul,mul_comm (C ((k+ 1:ℕ):ℂ)),mul_assoc,
      bPoly_step,←mul_assoc,ih,descPochhammer_succ_right]
    simp

theorem bPoly_natDegree (k:ℕ):(bPoly k).natDegree=k:=by
  have hh:=congrArg Polynomial.natDegree (bPoly_scaled k)
  rw [natDegree_C_mul (by exact_mod_cast Nat.factorial_ne_zero k),descPochhammer_natDegree] at hh
  exact hh

theorem bPoly_leadingCoeff (k:ℕ):(bPoly k).leadingCoeff=(k.factorial:ℂ)⁻¹:=by
  have hh:=congrArg Polynomial.leadingCoeff (bPoly_scaled k)
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,monic_descPochhammer ℂ k] at hh
  exact eq_inv_of_mul_eq_one_right hh

def revPoly (n k:ℕ):Polynomial ℂ := (bPoly k).comp (C ((n-1:ℕ):ℂ)-X)

theorem revPoly_eval {n:ℕ}(i:Fin n)(k:ℕ):
    (revPoly n k).eval (i.val:ℂ)=((n-1-i.val).choose k:ℂ):=by
  unfold revPoly
  rw [eval_comp]
  simp only [eval_sub,eval_C,eval_X]
  rw [←Nat.cast_sub (by have h:=i.isLt;omega)]
  exact bPoly_eval k _

theorem revPoly_degree (n k:ℕ):(revPoly n k).natDegree=k:=by
  unfold revPoly
  rw [show C ((n-1:ℕ):ℂ)-X=-(X-C ((n-1:ℕ):ℂ)) by ring,
    natDegree_comp,bPoly_natDegree,natDegree_neg,natDegree_X_sub_C,mul_one]

theorem revPoly_lc (n k:ℕ):(revPoly n k).leadingCoeff=
    (k.factorial:ℂ)⁻¹ * (-1:ℂ)^k:=by
  unfold revPoly
  rw [show C ((n-1:ℕ):ℂ)-X=-(X-C ((n-1:ℕ):ℂ)) by ring,
    leadingCoeff_comp (by rw [natDegree_neg,natDegree_X_sub_C];omega),bPoly_natDegree,bPoly_leadingCoeff,
    leadingCoeff_neg,leadingCoeff_X_sub_C]

#print axioms tail_hockey
#print axioms revPoly_lc
end
end Pancake
