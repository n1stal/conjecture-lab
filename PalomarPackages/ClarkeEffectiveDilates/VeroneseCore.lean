module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

abbrev Series := PowerSeries ℤ

/-- Effectivity in the two-character representation ring: identity values
dominate absolute involution values coefficientwise. -/
def dominates (f g:Series):Prop := ∀ n:ℕ, |coeff n g|≤coeff n f

def select (m:ℕ)(f:Series):Series := PowerSeries.mk fun n=>coeff (m*n) f

theorem select_coeff (m:ℕ)(f:Series)(n:ℕ):
    coeff n (select m f)=coeff (m*n) f := coeff_mk _ _

theorem select_add (m:ℕ)(f g:Series):
    select m (f+g)=select m f+select m g := by
  ext n; simp [select]

theorem select_sub (m:ℕ)(f g:Series):
    select m (f-g)=select m f-select m g := by
  ext n; simp [select]

theorem select_X (m:ℕ)(hm:0<m)(f:Series):
    select m ((X:Series)^m*f)=X*select m f := by
  ext n
  cases n with
  | zero =>
    rw [select_coeff, Nat.mul_zero,coeff_X_pow_mul',show (X:Series)=X^1 by simp,coeff_X_pow_mul']
    simp [show ¬m≤0 by omega]
  | succ n =>
    rw [select_coeff,show m*(n+1)=n*m+m by ring,coeff_X_pow_mul']
    have hm':m≤n*m+m:=by omega
    rw [ite_eq_left hm',Nat.add_sub_cancel,show (X:Series)=X^1 by simp,
      coeff_X_pow_mul']
    simp [select_coeff,Nat.mul_comm]

theorem select_minus (m:ℕ)(hm:0<m)(p:ℕ)(f:Series):
    select m (((1-(X:Series)^m)^p)*f) = (1-X)^p*select m f := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',mul_assoc,sub_mul,one_mul,select_sub,select_X m hm,ih,
      pow_succ',mul_assoc,sub_mul,one_mul]

theorem select_plus (m:ℕ)(hm:0<m)(q:ℕ)(f:Series):
    select m (((1+(X:Series)^m)^q)*f) = (1+X)^q*select m f := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ',mul_assoc,add_mul,one_mul,select_add,select_X m hm,ih,
      pow_succ',mul_assoc,add_mul,one_mul]

theorem select_dom (m:ℕ)(f g:Series)(h:dominates f g):dominates (select m f) (select m g) := by
  intro n
  simp only [select_coeff]
  exact h _

theorem dominates_mul (f g F G:Series)(h:dominates f g)(H:dominates F G):
    dominates (f*F) (g*G) := by
  intro n
  rw [coeff_mul,coeff_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro ij _
  rw [abs_mul]
  exact mul_le_mul (h ij.1) (H ij.2) (abs_nonneg _) ((abs_nonneg _).trans (h ij.1))

theorem dominates_pow (f g:Series)(h:dominates f g)(n:ℕ):
    dominates (f^n) (g^n) := by
  induction n with
  | zero => intro i; simp [coeff_one]; split_ifs <;> decide
  | succ n ih => rw [pow_succ,pow_succ];exact dominates_mul _ _ _ _ ih h

end
end ClarkeDilates
