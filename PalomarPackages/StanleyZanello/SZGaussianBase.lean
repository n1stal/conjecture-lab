module
public import SZBasic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SZ
open Polynomial
open scoped BigOperators

/-- The Gaussian binomial polynomial for the k by A rectangle by q-Pascal. -/
noncomputable def gaussian (k A : ℕ) : Polynomial ℤ :=
  Nat.rec (motive := fun _kMotive : ℕ => ℕ → Polynomial ℤ) (fun _aBase => 1)
    (fun _kStep g a => Nat.rec (motive := fun _aMotive : ℕ => Polynomial ℤ)
      1 (fun b p => p+X^(b+1)*g (b+1)) a) k A

@[simp] theorem gaussian_zero_left (A : ℕ) : gaussian 0 A=1 := by rfl
@[simp] theorem gaussian_zero_right (k : ℕ) : gaussian k 0=1 := by cases k <;> rfl

theorem gaussian_succ (k A : ℕ) :
    gaussian (k+1) (A+1)=gaussian (k+1) A+X^(A+1)*gaussian k (A+1) := by rfl

noncomputable def denProd (k : ℕ) : Polynomial ℤ := ∏ i∈Finset.range k, (1-X^(i+1))
noncomputable def numProd (k A : ℕ) : Polynomial ℤ := ∏ i∈Finset.range k, (1-X^(A+i+1))

theorem den_succ (k : ℕ) : denProd (k+1)=denProd k*(1-X^(k+1)) := by
  unfold denProd
  rw [Finset.prod_range_succ]

theorem num_succ_last (k A : ℕ) : numProd (k+1) A=numProd k A*(1-X^(A+k+1)) := by
  unfold numProd
  rw [Finset.prod_range_succ]

theorem num_succ_first (k A : ℕ) : numProd (k+1) A = (1-X^(A+1))*numProd k (A+1) := by
  unfold numProd
  rw [Finset.prod_range_succ',mul_comm]
  simp only [Nat.add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  congr 2
  omega

theorem num_zero_width (k : ℕ) : numProd k 0=denProd k := by simp [numProd,denProd]

theorem gaussian_product (k A : ℕ) : denProd k*gaussian k A = numProd k A := by
  induction k generalizing A with
  | zero => simp [denProd,numProd]
  | succ k ihk =>
    induction A with
    | zero => simp [num_zero_width]
    | succ A ihA =>
      rw [gaussian_succ]
      calc
        _ = denProd (k+1)*gaussian (k+1) A+
            X^(A+1)*(1-X^(k+1))*(denProd k*gaussian k (A+1)) := by
          rw [den_succ]
          ring
        _ = numProd (k+1) A+X^(A+1)*(1-X^(k+1))*numProd k (A+1) := by rw [ihA,ihk]
        _ = numProd (k+1) (A+1) := by
          rw [num_succ_first k A,num_succ_last]
          have hpow : (X:Polynomial ℤ)^(A+1+k+1)=X^(A+1)*X^(k+1) := by
            rw [show A+1+k+1=(A+1)+(k+1) by omega,pow_add]
          rw [hpow]
          ring

theorem den_eval_zero (k : ℕ) : (denProd k).eval 0=1 := by
  unfold denProd
  rw [Polynomial.eval_prod]
  simp

theorem den_ne_zero (k : ℕ) : denProd k≠0 := by
  intro h
  have h' := den_eval_zero k
  rw [h] at h'
  norm_num at h'

theorem gaussian_alt (k A : ℕ) :
    gaussian (k+1) (A+1)=gaussian k (A+1)+X^(k+1)*gaussian (k+1) A := by
  apply mul_left_cancel₀ (den_ne_zero (k+1))
  rw [gaussian_product]
  symm
  calc
    _ = (denProd k*gaussian k (A+1))*(1-X^(k+1))+
        X^(k+1)*(denProd (k+1)*gaussian (k+1) A) := by
      rw [den_succ]
      ring
    _ = numProd k (A+1)*(1-X^(k+1))+X^(k+1)*numProd (k+1) A := by rw [gaussian_product,gaussian_product]
    _ = numProd (k+1) (A+1) := by
      rw [num_succ_first k A,num_succ_last]
      have hpow : (X:Polynomial ℤ)^(A+1+k+1)=X^(A+1)*X^(k+1) := by
        rw [show A+1+k+1=(A+1)+(k+1) by omega,pow_add]
      rw [hpow]
      ring

def coeffZ (P : Polynomial ℤ) (r : ℤ) : ℤ := if r<0 then 0 else P.coeff r.toNat

@[simp] theorem coeffZ_neg (P : Polynomial ℤ) {r : ℤ} (hr : r<0) : coeffZ P r=0 := by simp [coeffZ,hr]

theorem coeffZ_add (P Q : Polynomial ℤ) (r : ℤ) :
    coeffZ (P+Q) r=coeffZ P r+coeffZ Q r := by
  unfold coeffZ
  split_ifs <;> simp

theorem coeffZ_sub (P Q : Polynomial ℤ) (r : ℤ) :
    coeffZ (P-Q) r=coeffZ P r-coeffZ Q r := by
  unfold coeffZ
  split_ifs <;> simp

theorem coeffZ_one (r : ℤ) : coeffZ 1 r=if r=0 then 1 else 0 := by
  by_cases hr : r<0
  · simp [coeffZ,hr,show r≠0 by omega]
  · by_cases h : r=0
    · subst r; simp [coeffZ]
    · simp [coeffZ,hr,h,Polynomial.coeff_one,show r.toNat≠0 by omega]

theorem coeffZ_shift (P : Polynomial ℤ) (d : ℕ) (r : ℤ) :
    coeffZ (X^d*P) r=coeffZ P (r-d) := by
  unfold coeffZ
  by_cases hr : r<0
  · have hd : r-(d:ℤ)<0 := by omega
    simp [hr,hd]
  · rw [ite_eq_right hr,Polynomial.coeff_X_pow_mul']
    by_cases hd : r-(d:ℤ)<0
    · have hn : ¬d≤r.toNat := by omega
      simp [hd,hn]
    · have hn : d≤r.toNat := by omega
      have ht : r.toNat-d=(r-(d:ℤ)).toNat := by omega
      rw [ite_eq_left hn,ite_eq_right hd,ht]

theorem coeffZ_gaussian_succ (k A : ℕ) (r : ℤ) :
    coeffZ (gaussian (k+1) (A+1)) r =
      coeffZ (gaussian (k+1) A) r+coeffZ (gaussian k (A+1)) (r-(A+1:ℕ)) := by
  rw [gaussian_succ,coeffZ_add,coeffZ_shift]

theorem coeffZ_gaussian_alt (k A : ℕ) (r : ℤ) :
    coeffZ (gaussian (k+1) (A+1)) r =
      coeffZ (gaussian k (A+1)) r+coeffZ (gaussian (k+1) A) (r-(k+1:ℕ)) := by
  rw [gaussian_alt,coeffZ_add,coeffZ_shift]

theorem gaussian_symmetry (k A : ℕ) (r : ℤ) :
    coeffZ (gaussian k A) ((k:ℤ)*(A:ℤ)-r)=coeffZ (gaussian k A) r := by
  induction k generalizing A r with
  | zero => simp [coeffZ_one]
  | succ k ihk =>
    induction A generalizing r with
    | zero => simp [coeffZ_one]
    | succ A ihA =>
      rw [coeffZ_gaussian_succ,coeffZ_gaussian_alt]
      have h1 : ((k+1:ℕ):ℤ)*((A+1:ℕ):ℤ)-r =
        ((k+1:ℕ):ℤ)*(A:ℤ)-(r-((k+1:ℕ):ℤ)) := by push_cast; ring
      have h2 : ((k+1:ℕ):ℤ)*((A+1:ℕ):ℤ)-r-((A+1:ℕ):ℤ) =
        (k:ℤ)*((A+1:ℕ):ℤ)-r := by push_cast; ring
      rw [h1,ihA,show ((k+1:ℕ):ℤ)*(A:ℤ)-(r-((k+1:ℕ):ℤ))-((A+1:ℕ):ℤ) =
        (k:ℤ)*((A+1:ℕ):ℤ)-r by push_cast; ring,ihk]
      ring

theorem gaussian_zero_above (k A : ℕ) (r : ℤ) (hr : (k:ℤ)*A<r) :
    coeffZ (gaussian k A) r=0 := by
  rw [←gaussian_symmetry k A r,coeffZ_neg _ (by omega)]

end SZ
