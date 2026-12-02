module
public import JacobianMinimal
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharZero K]

theorem log_iff_Q_divides (chain:Bool)(z:Vectors K):
    logarithmic chain z ↔ Q chain∣derive z (Q chain) := by
  constructor
  · intro h
    have hc : ∀e:Fin 7,∃c:S K,derive z (factor chain e)=c*factor chain e := by
      intro e
      obtain ⟨c,hc⟩:=h e
      exact ⟨c,by rw [derive_factor,hc,mul_comm]⟩
    choose c hc using hc
    refine ⟨∑e:Fin 7,c e,?_⟩
    exact (derive_product_quot z chain univ c (fun e _=>hc e)).trans (mul_comm _ _)
  · intro h e
    have hQ : Q (K:=K) chain = factor chain e * ∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f :=
      (mul_prod_erase _ _ (mem_univ e)).symm
    have hn : ¬factor (K:=K) chain e ∣ ∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f :=
      not_dvd_product (factor_prime chain e) _ _ (fun f hf=>factor_not_dvd chain e f (Ne.symm (mem_erase.mp hf).1))
    have hpQ:factor (K:=K) chain e∣Q chain:=⟨_,hQ⟩
    have hp := dvd_trans hpQ h
    rw [hQ,derive_mul] at hp
    have hd : factor (K:=K) chain e ∣ derive z (factor chain e)*∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f := by
      have ha:=dvd_sub hp (dvd_mul_right (factor (K:=K) chain e) (derive z (∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f)))
      rwa [add_sub_cancel_right] at ha
    have hder:=((factor_prime (K:=K) chain e).dvd_mul.mp hd).resolve_right hn
    rwa [derive_factor] at hder

theorem Q_mem_jacobian (chain:Bool):Q (K:=K) chain∈jacobianIdeal chain := by
  rw [←jacobian_range]
  refine ⟨(C ((7:K)⁻¹):S K)•basisVec (K:=K) chain 0,?_⟩
  rw [map_smul,jacobian_basis,logCoeff_euler]
  change C ((7:K)⁻¹)*(7*Q (K:=K) chain)=Q (K:=K) chain
  have h := divideSeven_identity (K:=K) (1:S K)
  unfold divideSeven at h
  rw [mul_one] at h
  rw [←mul_assoc,h,one_mul]

#print axioms log_iff_Q_divides
#print axioms Q_mem_jacobian
end
end LWWFree
