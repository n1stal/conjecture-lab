module
public import OscClosedForm
public import OscBandFailures
@[expose] public section
namespace Oscillation
theorem principal_mobius_closed_form :
    (∀ r : ℕ, 3≤r → mu (W (2*r-2)) =
      -(jordan2 r-2*(r.totient:ℤ)+residueCorrection r 1)) ∧
    (∀ r : ℕ, 2≤r → mu (W (2*r-1)) =
      jordan2 r-(r.totient:ℤ)-residueCorrection r 2) ∧
    (∀ n : ℕ, mu (piece n 1)=mu (W n)) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have h:=even_closed_form r (by omega)
    rw [evenMu,ite_eq_left hr] at h
    unfold W
    omega
  · intro r hr
    have h:=odd_closed_form r (by omega)
    rw [oddMu,ite_eq_left hr] at h
    exact h
  · exact mu_phase
theorem brignall_marchant_conjecture_21 : ¬Conjecture21 := conjecture_21_printed_false
theorem normalization_corrected_conjecture_21 : ¬Conjecture21Corrected := conjecture_21_corrected_false
#print axioms principal_mobius_closed_form
#print axioms brignall_marchant_conjecture_21
#print axioms normalization_corrected_conjecture_21
end Oscillation
