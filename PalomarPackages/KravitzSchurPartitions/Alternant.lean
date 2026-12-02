module
public import Color
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n:ℕ} {V:Type*} [hF:Fintype V] [hD:DecidableEq V]
    (G:SimpleGraph V) [hA:DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def term (lam:Fin n→ℕ) (p:Equiv.Perm (Fin n)) (f:V→Fin n) : ℤ :=
  if Proper G f ∧ (∀i,(colorWeight f i:ℤ)=alpha lam p i) then
    ((Equiv.Perm.sign p : ℤˣ):ℤ) else 0

theorem exponent_eq (lam:Fin n→ℕ) (p:Equiv.Perm (Fin n)) (f:V→Fin n) :
    Finsupp.equivFunOnFinite.symm (colorWeight f) +
      Finsupp.equivFunOnFinite.symm (fun i=>n-1-(p i).val) =
      Finsupp.equivFunOnFinite.symm (fun i=>lam i+n-1-i.val) ↔
      ∀i, (colorWeight f i:ℤ)=alpha lam p i := by
  constructor
  · intro h i
    have h' := congrArg (fun d:Fin n→₀ℕ=>d i) h
    change colorWeight f i + (n-1-(p i).val) = lam i+n-1-i.val at h'
    have hi := i.isLt
    have hj := (p i).isLt
    unfold alpha
    omega
  · intro h
    ext i
    change colorWeight f i + (n-1-(p i).val) = lam i+n-1-i.val
    have hi := i.isLt
    have hj := (p i).isLt
    have he := h i
    unfold alpha at he
    omega

theorem schurCoeff_sum (lam:Fin n→ℕ) :
    schurCoeff G lam = ∑ p:Equiv.Perm (Fin n), ∑ f:V→Fin n, term G lam p f := by
  classical
  unfold schurCoeff chromaticPoly alternant
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hp : Proper G f
  · rw [ite_eq_left hp]
    unfold coloringMonomial term
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, one_mul]
    -- both exponents give the same proposition
    simp [hp, exponent_eq lam p f]
  · simp [hp,term]

end Kravitz
