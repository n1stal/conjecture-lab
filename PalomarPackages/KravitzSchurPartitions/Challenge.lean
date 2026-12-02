module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n : ℕ}

def MultipartiteVertex (mu : Fin n → ℕ) := Σ i : Fin n, Fin (mu i)

instance (mu : Fin n → ℕ) : Fintype (MultipartiteVertex mu) :=
  inferInstanceAs (Fintype (Σ i : Fin n, Fin (mu i)))

instance (mu:Fin n→ℕ) : DecidableEq (MultipartiteVertex mu) :=
  inferInstanceAs (DecidableEq (Σ i:Fin n, Fin (mu i)))

def multipartite (mu : Fin n → ℕ) : SimpleGraph (MultipartiteVertex mu) where
  Adj v w := v.1 ≠ w.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (mu : Fin n → ℕ) : DecidableRel (multipartite mu).Adj :=
  fun v w => inferInstanceAs (Decidable (v.1 ≠ w.1))

def Proper {V:Type*} (G : SimpleGraph V) (f : V → Fin n) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

instance {V:Type*} [hF:Fintype V] (G:SimpleGraph V) [hA:DecidableRel G.Adj]
    (f:V→Fin n) : Decidable (Proper G f) :=
  inferInstanceAs (Decidable (∀v w, G.Adj v w → f v ≠ f w))

def colorWeight {V:Type*} [hF:Fintype V] (f:V→Fin n) (i:Fin n):ℕ :=
  (Finset.univ.filter fun v=>f v=i).card

noncomputable def coloringMonomial {V:Type*} [hF:Fintype V] (f:V→Fin n) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (colorWeight f)) 1

noncomputable def chromaticPoly {V:Type*} [hF:Fintype V] [hD:DecidableEq V] (G:SimpleGraph V)
    [hA:DecidableRel G.Adj] (n:ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ f : V→Fin n, if Proper G f then coloringMonomial f else 0

noncomputable def alternant (n:ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ p:Equiv.Perm (Fin n), MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun i => n-1-(p i).val) ((Equiv.Perm.sign p : ℤˣ):ℤ)

noncomputable def schurCoeff {V:Type*} [hF:Fintype V] [hD:DecidableEq V] (G:SimpleGraph V)
    [hA:DecidableRel G.Adj] (lam:Fin n→ℕ) : ℤ :=
  (chromaticPoly G n * alternant n).coeff (Finsupp.equivFunOnFinite.symm fun i=>lam i+n-1-i.val)

/-- Every non-hook partition has a strictly negative Schur coefficient in the
chromatic symmetric function of a complete multipartite graph of the same order. -/
theorem kravitz_nonhook_schur_negative {n : ℕ} (lam : Fin n → ℕ)
    (hAnt : Antitone lam) (hPos : ∀ i, 0 < lam i)
    (hNonhook : ∃ j : Fin n, 0 < j.val ∧ 2 ≤ lam j) :
    ∃ mu : Fin n → ℕ, (∀ i, 0 < mu i) ∧
      (∑ i, mu i) = (∑ i, lam i) ∧
      schurCoeff (multipartite mu) lam < 0 := by
  sorry

end Kravitz
