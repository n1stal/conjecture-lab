module
public import FiniteHoleMargin

@[expose] public section
open Finset Complex Matrix Equiv
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1100000
variable {J Ω:Type*}[Fintype J][DecidableEq J][Fintype Ω][Nonempty Ω]

def permSignC (p:Perm J):ℂ:=((Equiv.Perm.sign p:ℤ):ℂ)

theorem permSignC_mul (p q:Perm J):permSignC (p*q)=permSignC p*permSignC q:=by
  unfold permSignC
  rw [Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]

theorem permSignC_inv (p:Perm J):permSignC p⁻¹=permSignC p:=by
  unfold permSignC
  rw [Equiv.Perm.sign_inv]

theorem permSignC_conj (p:Perm J):conj (permSignC p)=permSignC p:=by
  simp [permSignC]

theorem det_as_permSign (M:Matrix J J ℂ):
    M.det=∑p:Perm J,permSignC p*∏i,M (p i) i:=Matrix.det_apply' _

theorem perm_product_reindex (M:Matrix J J ℂ)(p q:Perm J):
    (∏i,M (p i) (q i))=∏i,M ((p*q⁻¹) i) i:=by
  apply Fintype.prod_equiv q
  intro i
  simp [Equiv.Perm.mul_apply]

theorem perm_det_inner (M:Matrix J J ℂ)(q:Perm J):
    (∑p:Perm J,permSignC p*permSignC q*∏i,M (p i) (q i))=M.det:=by
  rw [det_as_permSign]
  apply Fintype.sum_equiv (Equiv.mulRight q⁻¹)
  intro p
  change permSignC p*permSignC q*(∏i,M (p i) (q i))=
    permSignC (p*q⁻¹)*(∏i,M ((p*q⁻¹) i) i)
  rw [permSignC_mul,permSignC_inv,perm_product_reindex]

theorem perm_det_double_sum (M:Matrix J J ℂ):
    (∑q:Perm J,∑p:Perm J,permSignC p*permSignC q*∏i,M (p i) (q i))=
      ((Fintype.card J).factorial:ℂ)*M.det:=by
  simp_rw [perm_det_inner]
  rw [Finset.sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

def sampleMatrix (z:Ω→J→ℂ)(x:J→Ω):Matrix J J ℂ:=fun i j=>z (x j) i

/-- Exact determinant second moment of independent, identically
distributed finite complex vector columns: k! det of covariance.
No centering or Gaussian hypothesis is imposed. -/
theorem determinant_covariance_expect (z:Ω→J→ℂ):
    (𝔼 x:(J→Ω),(sampleMatrix z x).det*conj (sampleMatrix z x).det)=
      ((Fintype.card J).factorial:ℂ)*(covariance z).det:=by
  have e(x:J→Ω):(sampleMatrix z x).det*conj (sampleMatrix z x).det=
      ∑q:Perm J,∑p:Perm J,permSignC p*permSignC q*
        ∏i,z (x i) (p i)*conj (z (x i) (q i)):=by
    rw [det_as_permSign]
    simp only [map_sum,map_mul,map_prod,permSignC_conj,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro p _
    rw [Finset.prod_mul_distrib]
    unfold sampleMatrix
    ring
  simp_rw [e]
  rw [expect_sum_swap_complex]
  simp_rw [expect_sum_swap_complex]
  calc
    _=∑q:Perm J,∑p:Perm J,permSignC p*permSignC q*
          ∏i,𝔼 y:Ω,z y (p i)*conj (z y (q i)):=by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro p _
      rw [←Finset.mul_expect,expect_pi_product (fun i y=>z y (p i)*conj (z y (q i)))]
    _=_:=perm_det_double_sum (covariance z)

#print axioms determinant_covariance_expect
end
end SchmidtCollar
