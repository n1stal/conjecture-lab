module
public import FreeSpan
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

def Q (chain:Bool):S K:=∏ e:Fin 7,factor chain e

def derive (z:Vectors K)(p:S K):S K:=∑ i:Fin 4,z i*MvPolynomial.pderiv i p

theorem Q_ne_zero (chain:Bool):Q (K:=K) chain≠0 := by
  exact prod_ne_zero_iff.2 (fun e _=>(factor_prime chain e).ne_zero)

theorem Q_homogeneous (chain:Bool):(Q (K:=K) chain).IsHomogeneous 7 := by
  have h:=MvPolynomial.IsHomogeneous.prod (univ:Finset (Fin 7)) (factor (K:=K) chain) (fun _=>1)
    (fun e _=>delta_homogeneous (edges chain e).1 (edges chain e).2)
  simpa [Q] using h

theorem derive_X (z:Vectors K)(a:Fin 4):derive z (MvPolynomial.X a)=z a := by
  unfold derive
  simp only [MvPolynomial.pderiv_X]
  rw [sum_eq_single a]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem derive_Xv (z:Vectors K)(a:Fin 5):derive z (Xv a)=zv z a := by
  induction a using Fin.cases with
  | zero => simp [derive]
  | succ i => exact derive_X z i

theorem derive_sub (z:Vectors K)(p q:S K):derive z (p-q)=derive z p-derive z q := by
  unfold derive
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_sub,mul_sub]

theorem derive_mul (z:Vectors K)(p q:S K):derive z (p*q)=derive z p*q+p*derive z q := by
  unfold derive
  rw [sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [MvPolynomial.pderiv_mul]
  ring

theorem derive_factor (z:Vectors K)(chain:Bool)(e:Fin 7):
    derive z (factor chain e)=zv z (edges chain e).1-zv z (edges chain e).2 := by
  rw [factor,delta,derive_sub,derive_Xv,derive_Xv]

def jacobianMap (chain:Bool):Vectors K→ₗ[S K]S K where
  toFun z := derive z (Q chain)
  map_add' u v := by
    unfold derive
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _=>by change (u i+v i)*_=u i*_+v i*_; ring)
  map_smul' c u := by
    unfold derive
    change (∑ i:Fin 4,(c*u i)*MvPolynomial.pderiv i (Q chain))=c*∑ i:Fin 4,u i*MvPolynomial.pderiv i (Q chain)
    rw [mul_sum]
    apply sum_congr rfl; intro i _; ring

@[simp] theorem jacobianMap_apply (chain:Bool)(z:Vectors K):jacobianMap chain z=derive z (Q chain):=rfl

theorem not_dvd_product {p:S K}(hp:Prime p)(B:Finset (Fin 7))(f:Fin 7→S K)
    (h:∀ e∈B,¬p∣f e): ¬p∣∏ e∈B,f e := by
  induction B using Finset.induction_on with
  | empty =>
    simpa using (fun hd : p∣1 => hp.not_isUnit (isUnit_iff_dvd_one.mpr hd))
  | @insert e B he ih =>
    rw [prod_insert he]
    intro hd
    exact (hp.dvd_mul.mp hd).elim (h e (mem_insert_self _ _))
      (ih (fun i hi=>h i (mem_insert_of_mem hi)))

theorem ker_to_log (chain:Bool)(z:Vectors K)(hz:jacobianMap chain z=0):logarithmic chain z := by
  intro e
  have hQ : Q (K:=K) chain = factor chain e * ∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f :=
    (mul_prod_erase _ _ (mem_univ e)).symm
  rw [jacobianMap_apply,hQ,derive_mul] at hz
  have hd : factor (K:=K) chain e ∣ derive z (factor chain e)*∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f := by
    refine ⟨-(derive z (∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f)),?_⟩
    linear_combination hz
  have hn : ¬factor (K:=K) chain e ∣ ∏ f∈(univ:Finset (Fin 7)).erase e,factor chain f :=
    not_dvd_product (factor_prime chain e) _ _ (fun f hf=>factor_not_dvd chain e f (Ne.symm (mem_erase.mp hf).1))
  have hp := ((factor_prime (K:=K) chain e).dvd_mul.mp hd).resolve_right hn
  rwa [derive_factor] at hp

theorem derive_product_quot (z:Vectors K)(chain:Bool)(B:Finset (Fin 7))(c:Fin 7→S K)
    (hc:∀ e∈B,derive z (factor chain e)=c e*factor chain e):
    derive z (∏ e∈B,factor chain e)=(∑ e∈B,c e)*∏ e∈B,factor chain e := by
  induction B using Finset.induction_on with
  | empty => simp [derive]
  | @insert e B he ih =>
    rw [prod_insert he,derive_mul,hc e (mem_insert_self _ _),
      ih (fun f hf=>hc f (mem_insert_of_mem hf)),sum_insert he]
    ring

end
end LWWFree
