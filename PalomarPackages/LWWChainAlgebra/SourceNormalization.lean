module
public import HilbertPolynomial
public import Mathlib.Tactic.Ring
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E]

def sourceChiAt (M:Matroid E)(A:Finset E)(k:ℕ)(t:Fin k→ℚ):ℚ :=
  ∑ C:ChainsWithin A k,∏ i:Fin k,(-1:ℚ)^(C.val i).card*(t i)^(rk M A-rk M (C.val i))

theorem term_normalization (M:Matroid E)(A B:Finset E)(h:B⊆A)(t:ℚ)(ht:t≠0):
    termR M B t=(-1:ℚ)^rk M A*t^rk M A*((-1:ℚ)^B.card*(-t⁻¹)^(rk M A-rk M B)) := by
  let r:=rk M A
  let b:=rk M B
  let d:=r-b
  have he:r=b+d:=by have :=rk_mono M h; dsimp [r,b,d] at *; omega
  change (-1:ℚ)^(B.card+b)*t^b=(-1:ℚ)^r*t^r*((-1:ℚ)^B.card*(-t⁻¹)^d)
  have hsign : (-1:ℚ)^d*(-1:ℚ)^d=1 := by rw [←mul_pow]; norm_num
  have htinv : t^d*(t^d)⁻¹=1 :=mul_inv_cancel₀ (pow_ne_zero _ ht)
  have hneg : (-t⁻¹)^d=(-1:ℚ)^d*(t^d)⁻¹ := by rw [neg_pow,inv_pow]
  rw [hneg]
  simp only [he,pow_add]
  symm
  calc
    _ = ((-1:ℚ)^b*(-1:ℚ)^B.card*t^b)*((-1:ℚ)^d*(-1:ℚ)^d)*(t^d*(t^d)⁻¹) := by ring
    _ = _ := by rw [hsign,htinv]; ring

theorem literal_normalization (M:Matroid E)(A:Finset E)(ts:List ℚ)(ht:∀i:Fin ts.length,ts.get i≠0):
    literalNorm M A ts = (-1:ℚ)^(ts.length*rk M A)*
      (∏ i:Fin ts.length,(ts.get i.rev)^rk M A)*
      sourceChiAt M A ts.length (fun i=>-(ts.get i.rev)⁻¹) := by
  unfold literalNorm sourceChiAt
  rw [mul_sum]
  apply sum_congr rfl
  intro C _
  have hterm (i:Fin ts.length):=term_normalization M A _ (C.property.2 i) _ (ht i.rev)
  calc
    _ = ∏ i:Fin ts.length, (-1:ℚ)^rk M A*(ts.get i.rev)^rk M A*
      ((-1:ℚ)^(C.val i).card*(-(ts.get i.rev)⁻¹)^(rk M A-rk M (C.val i))) := by
      apply prod_congr rfl
      intro i _
      exact hterm i
    _ = _ := by rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,Nat.mul_comm]

#print axioms literal_normalization
end
end LWWAlgebra
