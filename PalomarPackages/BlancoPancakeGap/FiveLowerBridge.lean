module

public import FiveLowerBase

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
set_option maxHeartbeats 2000000

def thresholdQuad {n:ℕ}(x:Fin n→ℝ):ℝ:=∑i:Fin n,x i*thresholdSum x i

theorem realEnergyC_as_quad {n:ℕ}(c:ℝ)(x:Fin n→ℝ):
    realEnergyC c x=realWeight x-c*thresholdQuad x:=by
  unfold realEnergyC realWeight thresholdQuad
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem thresholdQuad_abs {n:ℕ}(x:Fin n→ℝ):|thresholdQuad x|≤(n:ℝ)*realNorm x:=by
  have hW:0≤ realWeight x:=by unfold realWeight;positivity
  have hU:0≤ realUnsigned x:=by rw [unsigned_pair_energy];positivity
  have hE:=real_half x
  have h0:realUnsigned x=realWeight x-thresholdQuad x:=by
    unfold realUnsigned realWeight thresholdQuad
    rw [←sum_sub_distrib]
  have h1:realEnergy x=realWeight x+thresholdQuad x:=by
    unfold realEnergy realWeight thresholdQuad
    rw [←sum_add_distrib]
  rw [h0] at hU
  rw [h1] at hE
  have hT:|thresholdQuad x|≤ realWeight x:=abs_le.mpr ⟨by linarith,by linarith⟩
  apply hT.trans
  unfold realWeight realNorm
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Nat.succ_le_of_lt i.isLt

theorem finite_lower_real {n:ℕ}(ci:ℤ)(c:ℝ)
    (hc:|c-(ci:ℝ)/100000000|≤ 1/100000000)
    (hquad:∀x:Fin n→ℝ,0≤ intQuad (natLowerInt n ci) x)
    (x:Fin n→ℝ):((betaLowerN n:ℝ)/100000000)*realNorm x≤ realEnergyC c x:=by
  have h:=hquad x
  rw [natLowerInt_quad] at h
  have hL:((betaLowerN n:ℝ)+(n:ℝ))/100000000*realNorm x≤ realEnergyC ((ci:ℝ)/100000000) x:=by linarith
  have hT:=thresholdQuad_abs x
  have hN:0≤(n:ℝ)*realNorm x:=by unfold realNorm;positivity
  have hP:=mul_le_mul hc hT (abs_nonneg _) (by norm_num :0≤(1/100000000:ℝ))
  have hE:(c-(ci:ℝ)/100000000)*thresholdQuad x≤(n:ℝ)*realNorm x/100000000:=by
    have hh:=le_abs_self ((c-(ci:ℝ)/100000000)*thresholdQuad x)
    rw [abs_mul] at hh
    linarith
  rw [realEnergyC_as_quad] at hL ⊢
  nlinarith only [hL,hE]

theorem finite_lower_natural {n:ℕ}(hn:0< n)(ci:ℤ)(c:ℝ)
    (hc:|c-(ci:ℝ)/100000000|≤ 1/100000000)
    (hquad:∀x:Fin n→ℝ,0≤ intQuad (natLowerInt n ci) x):
    ((betaLowerN n:ℝ)/100000000)≤ naturalBeta n c:=by
  apply naturalBeta_bound_of_form _ _ hn
  intro v
  rw [naturalNorm_parts,naturalEnergyC_parts]
  have h1:=finite_lower_real ci c hc hquad (fun i=>(v i).re)
  have h2:=finite_lower_real ci c hc hquad (fun i=>(v i).im)
  linarith

theorem a5_close : |a5-((30901700:ℤ):ℝ)/100000000|≤(1/100000000:ℝ):=by
  rw [abs_le]
  norm_num
  constructor <;> linarith [a5_bounds.1,a5_bounds.2]

theorem b5_close : |(-b5)-((-80901700:ℤ):ℝ)/100000000|≤(1/100000000:ℝ):=by
  rw [abs_le]
  norm_num
  constructor <;> linarith [a5_bounds.1,a5_bounds.2,b5_eq]

end
end Pancake
