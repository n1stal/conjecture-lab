module
public import Fidelity
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n:ℕ}

theorem coloringMonomial_eq_prod {V:Type*} [hF:Fintype V] (f:V→Fin n) :
    coloringMonomial f = ∏ v, (MvPolynomial.X (f v):MvPolynomial (Fin n) ℤ) := by
  classical
  unfold coloringMonomial
  rw [MvPolynomial.monic_monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i=>pow_zero (MvPolynomial.X i))]
  change (∏ i, (MvPolynomial.X i: MvPolynomial (Fin n) ℤ)^colorWeight f i) = _
  rw [← Finset.prod_fiberwise' Finset.univ f (fun j=>(MvPolynomial.X j: MvPolynomial (Fin n) ℤ))]
  simp [colorWeight]

theorem chromaticPoly_eq {V:Type*} [hF:Fintype V] [hD:DecidableEq V]
    (G:SimpleGraph V) [hA:DecidableRel G.Adj] :
    chromaticPoly G n = ∑ f:V→Fin n, if Proper G f then
      ∏ v, (MvPolynomial.X (f v):MvPolynomial (Fin n) ℤ) else 0 := by
  simp only [chromaticPoly,coloringMonomial_eq_prod]

theorem multipartite_card (mu:Fin n→ℕ) :
    Fintype.card (MultipartiteVertex mu) = ∑ i, mu i := by
  change Fintype.card (Σ i:Fin n, Fin (mu i)) = _
  simp

end Kravitz
