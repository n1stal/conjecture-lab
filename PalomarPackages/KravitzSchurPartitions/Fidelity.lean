module
public import Alternant

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n:ℕ}

/-- The determinant numerator of the ordinary Schur polynomial in n variables. -/
noncomputable def schurNumerator (lam:Fin n→ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ p:Equiv.Perm (Fin n), MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun i => lam (p i)+n-1-(p i).val)
    ((Equiv.Perm.sign p:ℤˣ):ℤ)

theorem shifted_strictAnti {lam:Fin n→ℕ} (h:Antitone lam) :
    StrictAnti (fun i=>lam i+n-1-i.val) := by
  intro i j hij
  have hL := h hij.le
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val<j.val:=hij
  change lam j + n-1-j.val < lam i+n-1-i.val
  omega

theorem shift_match {lam mu:Fin n→ℕ} (hlam:Antitone lam) (hmu:Antitone mu)
    (p:Equiv.Perm (Fin n)) :
    (Finsupp.equivFunOnFinite.symm (fun i=>mu (p i)+n-1-(p i).val) =
      Finsupp.equivFunOnFinite.symm (fun i=>lam i+n-1-i.val)) ↔
      p=Equiv.refl _ ∧ lam=mu := by
  constructor
  · intro h
    have he : ∀i, mu (p i)+n-1-(p i).val = lam i+n-1-i.val := by
      intro i
      exact congrArg (fun v:Fin n→₀ℕ=>v i) h
    have hp : StrictMono p := by
      intro i j hij
      have h2:=shifted_strictAnti hlam hij
      change lam j+n-1-j.val < lam i+n-1-i.val at h2
      rw [←he i,←he j] at h2
      exact (shifted_strictAnti hmu).lt_iff_gt.mp h2
    have hp' : p=Equiv.refl _ := Equiv.ext fun i=>congrFun hp.eq_id i
    refine ⟨hp',?_⟩
    subst p
    funext i
    have hi:=i.isLt
    have hh:=he i
    change mu i+n-1-i.val = lam i+n-1-i.val at hh
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem schurNumerator_coeff {lam mu:Fin n→ℕ} (hlam:Antitone lam) (hmu:Antitone mu) :
    (schurNumerator mu).coeff
      (Finsupp.equivFunOnFinite.symm (fun i=>lam i+n-1-i.val)) =
      if lam=mu then 1 else 0 := by
  classical
  unfold schurNumerator
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : lam=mu
  · subst mu
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (Equiv.refl _)]
    · simp
    · intro p _ hp
      simp [shift_match hlam hlam,hp]
    · simp
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro p _
    simp [shift_match hlam hmu,he]

/-- If an ordinary Schur expansion has been multiplied by its Vandermonde denominator,
the selected alternating coefficient is exactly the ordinary Schur coefficient. -/
theorem coefficient_fidelity {V:Type*} [hF:Fintype V] [hD:DecidableEq V]
    (G:SimpleGraph V) [hA:DecidableRel G.Adj] (lam:Fin n→ℕ)
    (hlam:Antitone lam) (S:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℤ)
    (hS:∀mu∈S,Antitone mu)
    (hExp:chromaticPoly G n * alternant n =
      ∑ mu∈S, MvPolynomial.C (c mu)*schurNumerator mu)
    (hMem:lam∈S) : schurCoeff G lam=c lam := by
  classical
  unfold schurCoeff
  rw [hExp,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single lam]
  · rw [MvPolynomial.coeff_C_mul,schurNumerator_coeff hlam hlam]
    simp
  · intro mu hmu hne
    rw [MvPolynomial.coeff_C_mul,schurNumerator_coeff hlam (hS mu hmu)]
    simp [Ne.symm hne]
  · intro hn
    exact False.elim (hn hMem)

end Kravitz
