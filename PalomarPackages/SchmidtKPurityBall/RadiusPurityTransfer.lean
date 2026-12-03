module
public import StrictTwoRadius

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 650000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- The same exact purity rescaling applies to an arbitrary real
squared radius, including strict improvements of the integer bound. -/
theorem radius_to_purity(k:ℕ)(r:ℝ)
    (hball:∀Y:Mat A B,Y.PosSemidef→eFrob (Y-1)≤r→schmidtK k Y)
    (X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:r<(Fintype.card (A×B):ℝ))
    (hp:purity X≤((Fintype.card (A×B):ℝ)-r)⁻¹):
    schmidtK k X:=by
  have p:=density_purity_pos hx.isHermitian ht
  let s:ℝ:=(purity X)⁻¹
  have sp:0<s:=inv_pos.mpr p
  have si:s*(purity X)=1:=inv_mul_cancel₀ p.ne'
  have low:(Fintype.card (A×B):ℝ)-r≤s:=by
    have hp0:0<(Fintype.card (A×B):ℝ)-r:=sub_pos.mpr hd
    have e:=mul_le_mul_of_nonneg_left hp hp0.le
    rw [mul_inv_cancel₀ hp0.ne'] at e
    dsimp [s]
    rw [←one_div]
    exact (le_div_iff₀ p).2 e
  have dev:eFrob (s •X-1)≤r:=by
    rw [density_scaled_dev hx.isHermitian ht s]
    have e:s^2*purity X=s:=by rw [pow_two,mul_assoc,si,mul_one]
    linarith
  have h:=hball (s •X) (hx.smul sp.le) dev
  have t:=SNk_smul h s⁻¹ (inv_nonneg.mpr sp.le)
  simpa [smul_smul,inv_mul_cancel₀ sp.ne'] using t

theorem radius_to_absolute_purity(k:ℕ)(r:ℝ)
    (hball:∀Y:Mat A B,Y.PosSemidef→eFrob (Y-1)≤r→schmidtK k Y)
    (X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:r<(Fintype.card (A×B):ℝ))
    (hp:purity X≤((Fintype.card (A×B):ℝ)-r)⁻¹):
    ∀U:unitary (Mat A B),schmidtK k ((U:Mat A B)*X*(U:Mat A B)ᴴ):=by
  intro U
  have hY:=hx.mul_mul_conjTranspose_same (U:Mat A B)
  have hu:(U:Mat A B)ᴴ*(U:Mat A B)=1:=U.property.1
  have tr:((U:Mat A B)*X*(U:Mat A B)ᴴ).trace=1:=by rw [trace_mul_cycle,hu,Matrix.one_mul,ht]
  have pur:purity ((U:Mat A B)*X*(U:Mat A B)ᴴ)=purity X:=by
    rw [purity_eq_eFrob hY.isHermitian,purity_eq_eFrob hx.isHermitian,unitary_frob]
  apply radius_to_purity k r hball _ hY tr hd
  rw [pur]
  exact hp

/-- Strict dimension-uniform improvement of the sufficient absolute
Schmidt-two purity threshold. The same epsilon works in every local
dimension, and no global unitary restriction is imposed. -/
theorem strict_two_absolute_purity:
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→X.trace=1→
      (2+e)<(Fintype.card (Fin m×Fin n):ℝ)→
      purity X≤((Fintype.card (Fin m×Fin n):ℝ)-(2+e))⁻¹→
      ∀U:unitary (Mat (Fin m) (Fin n)),schmidtK 2 ((U:Mat (Fin m) (Fin n))*X*(U:Mat (Fin m) (Fin n))ᴴ):=by
  obtain ⟨e,ep,he⟩:=strict_two_schmidt_radius
  refine ⟨e,ep,?_⟩
  intro m n X hx ht hd hp
  exact radius_to_absolute_purity 2 (2+e) (he m n) X hx ht hd hp
end
end SchmidtCollar
#print axioms SchmidtCollar.strict_two_absolute_purity
