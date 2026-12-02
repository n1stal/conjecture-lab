module

public import FiveLowerPositive
public import NaturalHarmonicExact
public import NegativeScalar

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
open scoped BigOperators
open Finset Complex
noncomputable section
set_option maxHeartbeats 2000000

theorem diag_dual_bound {l:ℕ}(x:Fin l→ℝ)(p:ℝ):
    -harmonic l*p^2≤ realWeight x+2*p*∑i,x i:=by
  have h:0≤∑i:Fin l,(i.val+1:ℝ)*(x i+p/(i.val+1:ℝ))^2:=by
    apply sum_nonneg
    intro i hi
    positivity
  have he:(∑i:Fin l,(i.val+1:ℝ)*(x i+p/(i.val+1:ℝ))^2)=
      realWeight x+2*p*∑i,x i+harmonic l*p^2:=by
    unfold realWeight harmonic
    rw [mul_sum,sum_mul,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hp:0<(i.val+1:ℝ):=by positivity
    field_simp
    ring
  rw [he] at h
  linarith

theorem negFive_dual {l:ℕ}(b:ℝ)(hb:0≤ b)(hb1:b≤ 1)(x:Fin l→ℝ)(z:ℝ):
    -b^2*harmonic l*z^2≤ realEnergyC (-b) x+2*b*z*∑i,x i:=by
  have hD:=diag_dual_bound x (b*z)
  have hA:=realEnergy_dual_exact x (b*z)
  have hS:=mul_le_mul_of_nonneg_right (exactS_le_harmonic l) (sq_nonneg (b*z))
  have hA':-harmonic l*(b*z)^2≤ realEnergy x+2*(b*z)*∑i,x i:=by linarith
  have h1:=mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hb1)
  have h2:=mul_le_mul_of_nonneg_left hA' hb
  rw [realEnergyC_mix_neg]
  nlinarith only [h1,h2]

def safeDen (n:ℕ):ℝ:=(n:ℝ)-1/5-(66/100:ℝ)*harmonic (n-2)
def safeE (n:ℕ):ℝ:=(66/100:ℝ)/safeDen n
def safeLam (n:ℕ):ℝ:=1-safeE n

theorem safeDen_pos {n:ℕ}(hn:2≤ n):0< safeDen n:=by
  unfold safeDen
  have h:=harmonic_le_n (n-2)
  rw [Nat.cast_sub hn,Nat.cast_ofNat] at h
  have hnR:(2:ℝ)≤ n:=by exact_mod_cast hn
  linarith

theorem safeE_pos {n:ℕ}(hn:2≤ n):0< safeE n:=
  div_pos (by norm_num) (safeDen_pos hn)

theorem safeE_mul {n:ℕ}(hn:2≤ n):safeE n*safeDen n=66/100:=by
  unfold safeE
  field_simp [ne_of_gt (safeDen_pos hn)]

theorem safe_neg_real {l:ℕ}(b:ℝ)(hb:4/5≤ b)(hb1:b≤ 81/100)(x:Fin (l+2)→ℝ):
    safeLam (l+2)*realNorm x≤ realEnergyC (-b) x:=by
  let e:=safeE (l+2)
  let a:=leftVal x
  let z:=rightVal x
  let y:=midSlice x
  have he:0< e:=safeE_pos (by omega)
  have hb0:0≤ b:=by linarith
  have hbL:b≤ 1:=by linarith
  have hB:b^2≤ 66/100:=by nlinarith [pow_le_pow_left₀ hb0 hb1 2]
  have hH:0≤ harmonic l:=by unfold harmonic;positivity
  have hD:=negFive_dual b hb0 hbL y z
  have hID:e*safeDen (l+2)=66/100:=safeE_mul (by omega)
  have hE:b^2/e≤ safeDen (l+2):=by
    apply (div_le_iff₀ he).mpr
    nlinarith only [hID,hB]
  have hTT:safeDen (l+2)=(l+1:ℝ)+4/5-(66/100:ℝ)*harmonic l:=by
    unfold safeDen
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  rw [hTT] at hE
  have hRes:0≤(l+1:ℝ)+b+e-b^2*harmonic l-b^2/e:=by
    have hh:=mul_le_mul_of_nonneg_right hB hH
    linarith
  have hq:0≤ e*a^2+2*b*a*z+((l+1:ℝ)+b+e)*z^2-b^2*harmonic l*z^2:=by
    have heq:e*(a+b*z/e)^2+((l+1:ℝ)+b+e-b^2*harmonic l-b^2/e)*z^2=
      e*a^2+2*b*a*z+((l+1:ℝ)+b+e)*z^2-b^2*harmonic l*z^2:=by field_simp [he.ne'];ring
    rw [←heq]
    positivity
  have hYn:0≤ realNorm y:=by unfold realNorm;positivity
  have hEy:=mul_nonneg he.le hYn
  rw [norm_split,energyC_split]
  change (1-e)*(a^2+realNorm y+z^2)≤ a^2-2*(-b)*a*z+(l+2-(-b):ℝ)*z^2+realEnergyC (-b) y+realNorm y-2*(-b)*z*∑i,y i
  nlinarith only [hq,hD,hEy]

theorem safe_neg_beta {n:ℕ}(hn:2≤ n):safeLam n≤ naturalBeta n (-b5):=by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 l]
  apply naturalBeta_bound_of_form _ _ (by omega)
  intro v
  rw [naturalNorm_parts,naturalEnergyC_parts]
  have hb:4/5≤ b5:=by linarith [a5_bounds.1,b5_eq]
  have hb1:b5≤ 81/100:=by linarith [a5_bounds.2,b5_eq]
  have h1:=safe_neg_real b5 hb hb1 (fun i=>(v i).re)
  have h2:=safe_neg_real b5 hb hb1 (fun i=>(v i).im)
  linarith

#print axioms safe_neg_beta
end
end Pancake
