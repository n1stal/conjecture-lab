module

public import PancakeFiveRoots
public import PositiveNaturalEigen
public import PairHarmonicBounds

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

def realEnergyC {n:ℕ}(c:ℝ)(x:Fin n→ℝ):ℝ:=∑i:Fin n,((i.val+1:ℝ)*x i^2-c*x i*thresholdSum x i)

theorem realEnergyC_mix_pos {n:ℕ}(c:ℝ)(x:Fin n→ℝ):
    realEnergyC c x=(1-c)*realWeight x+c*realUnsigned x:=by
  unfold realEnergyC realWeight realUnsigned
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem realEnergyC_mix_neg {n:ℕ}(c:ℝ)(x:Fin n→ℝ):
    realEnergyC c x=(1+c)*realWeight x-c*realEnergy x:=by
  unfold realEnergyC realWeight realEnergy
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem naturalEnergyC_parts {n:ℕ}(c:ℝ)(v:Fin n→ℂ):
    naturalEnergy c v=realEnergyC c (fun i=>(v i).re)+realEnergyC c (fun i=>(v i).im):=by
  have he:naturalEnergy c v=((c+1)/2)*naturalEnergy 1 v+(1-(c+1)/2)*naturalEnergy (-1) v:=by
    convert naturalEnergy_affine 1 (-1) ((c+1)/2) v using 1
    ring
  rw [he,naturalUnsigned_parts,naturalEnergy_parts]
  have h (x:Fin n→ℝ):realEnergyC c x=((c+1)/2)*realUnsigned x+(1-(c+1)/2)*realEnergy x:=by
    unfold realEnergyC realUnsigned realEnergy
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [h,h]
  ring

theorem realEnergyC_weighted {n:ℕ}(c:ℝ)(hc0:-81/100≤ c)(hc1:c≤ 31/100)(x:Fin n→ℝ):
    (59/100:ℝ)*realWeight x≤ realEnergyC c x:=by
  have hW:0≤ realWeight x:=by unfold realWeight;positivity
  by_cases h:0≤ c
  · rw [realEnergyC_mix_pos]
    have hU:0≤ realUnsigned x:=by rw [unsigned_pair_energy]; positivity
    have hm:=mul_nonneg h hU
    nlinarith only [mul_le_mul_of_nonneg_right hc1 hW,hm,hW]
  · rw [realEnergyC_mix_neg]
    have hR:=real_half x
    have hm:=mul_le_mul_of_nonneg_left hR (show 0≤ -c by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hc0 hW,hm,hW]

theorem realEnergyC_dual {n:ℕ}(c:ℝ)(hc0:-81/100≤ c)(hc1:c≤ 31/100)(x:Fin n→ℝ)(b:ℝ):
    -(c^2/(59/100:ℝ))*harmonic n*b^2≤ realEnergyC c x-2*c*b*∑i,x i:=by
  have h:=realEnergyC_weighted c hc0 hc1 x
  have hC:0≤(∑i:Fin n,((59/100:ℝ)*(i.val+1:ℝ))*
      (x i-c*b/((59/100:ℝ)*(i.val+1:ℝ)))^2):=by
    apply sum_nonneg
    intro i hi
    positivity
  have he:(∑i:Fin n,((59/100:ℝ)*(i.val+1:ℝ))*(x i-c*b/((59/100:ℝ)*(i.val+1:ℝ)))^2)=
      (59/100:ℝ)*realWeight x-2*c*b*∑i,x i+(c^2/(59/100:ℝ))*harmonic n*b^2:=by
    unfold realWeight harmonic
    rw [mul_sum,mul_sum,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hpos:0<(i.val+1:ℝ):=by positivity
    field_simp
    ring
  rw [he] at hC
  nlinarith only [h,hC]

theorem energyC_split {l:ℕ}(c:ℝ)(x:Fin (l+2)→ℝ):
    realEnergyC c x=(leftVal x)^2-2*c*leftVal x*rightVal x+(l+2-c:ℝ)*(rightVal x)^2+
      realEnergyC c (midSlice x)+realNorm (midSlice x)-2*c*rightVal x*∑ i:Fin l,midSlice x i:=by
  let a:=leftVal x
  let b:=rightVal x
  let y:=midSlice x
  have hmid:∑i:Fin l,((i.val+2:ℝ)*(y i)^2-c*y i*(thresholdSum y i+b))=
      realEnergyC c y+realNorm y-c*b*∑i,y i:=by
    unfold realEnergyC realNorm
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  unfold realEnergyC
  rw [sum_mid_left_right,threshold_left,threshold_right,sum_mid_left_right]
  simp_rw [threshold_mid]
  have hh:(∑i:Fin l,(((midIdx i).val+1:ℝ)*(x (midIdx i))^2-
      c*x (midIdx i)*(thresholdSum (midSlice x) i+rightVal x)))=
      ∑i:Fin l,((i.val+2:ℝ)*(y i)^2-c*y i*(thresholdSum y i+b)):=by
    apply sum_congr rfl
    intro i hi
    simp only [midIdx,Fin.val_succ,Fin.val_castSucc]
    change (((i.val+1:ℕ):ℝ)+1)*(y i)^2-c*y i*(thresholdSum y i+b)=_
    push_cast
    ring
  rw [hh,hmid]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,one_mul,Fin.val_last,Nat.cast_add,Nat.cast_one]
  change a^2-c*a*b+(realEnergyC c y+realNorm y-c*b*∑i,y i)+
    ((l+1+1:ℝ)*b^2-c*b*(a+(∑i:Fin l,y i)+b))=_
  change _=a^2-2*c*a*b+(l+2-c:ℝ)*b^2+realEnergyC c y+realNorm y-2*c*b*∑i,y i
  ring

theorem harmonic28_bound : harmonic 28≤(31/7:ℝ):=by
  have h:(∑i∈range 28,(1:ℚ)/(i+1:ℚ))≤ 31/7:=by
    decide +kernel
  rw [harmonic_range]
  have hR:((∑i∈range 28,(1:ℚ)/(i+1:ℚ)):ℝ)≤((31/7:ℚ):ℝ):=by exact_mod_cast h
  push_cast at hR
  exact hR

theorem five_harmonic_bound {l:ℕ}(hl:28≤ l):harmonic l≤((l:ℝ)+3)/7:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  clear hl
  induction k with
  | zero => norm_num; exact harmonic28_bound
  | succ k ih =>
    rw [show 28+(k+1)=28+k+1 by omega,harmonic_succ]
    push_cast at ih ⊢
    have h1:1/(28+(k:ℝ)+1)≤ 1/7:=by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [show 0≤(k:ℝ) by positivity]
    linarith only [ih,h1]

theorem five_large_lower_real {l:ℕ}(hl:28≤ l)(c:ℝ)(hc0:-81/100≤ c)(hc1:c≤ 31/100)(x:Fin (l+2)→ℝ):
    (1-(87/100:ℝ)/(l+3:ℝ))*realNorm x≤ realEnergyC c x:=by
  let e:ℝ:=(87/100:ℝ)/(l+3:ℝ)
  let a:=leftVal x
  let b:=rightVal x
  let y:=midSlice x
  have he:0< e:=by unfold e;positivity
  have hlR:(28:ℝ)≤ l:=by exact_mod_cast hl
  have hC:c^2≤ 66/100:=by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0≤ c+81/100 by linarith)]
  have hC2:c^2/(59/100:ℝ)≤ 112/100:=by linarith
  have hH:=five_harmonic_bound hl
  have hH0:0≤ harmonic l:=by unfold harmonic;positivity
  have hT:(765/1000:ℝ)*(l+3:ℝ)≤(l+1-c:ℝ)-(c^2/(59/100:ℝ))*harmonic l:=by
    have hM:=mul_le_mul_of_nonneg_right hC2 hH0
    linarith [mul_le_mul_of_nonneg_left hH (by norm_num:0≤(112/100:ℝ))]
  have hQ:c^2/e≤(765/1000:ℝ)*(l+3:ℝ):=by
    apply (div_le_iff₀ he).mpr
    have heq:(765/1000:ℝ)*(l+3:ℝ)*e=66555/100000:=by unfold e;field_simp;ring
    rw [heq]
    linarith
  have hRes:0≤(l+1-c+e:ℝ)-(c^2/(59/100:ℝ))*harmonic l-c^2/e:=by linarith
  have hSq:0≤ e*(a-c*b/e)^2:=mul_nonneg he.le (sq_nonneg _)
  have heq:e*(a-c*b/e)^2+((l+1-c+e:ℝ)-(c^2/(59/100:ℝ))*harmonic l-c^2/e)*b^2=
      e*a^2-2*c*a*b+(l+1-c+e:ℝ)*b^2-(c^2/(59/100:ℝ))*harmonic l*b^2:=by field_simp;ring
  have hbd:0≤ e*a^2-2*c*a*b+(l+1-c+e:ℝ)*b^2-(c^2/(59/100:ℝ))*harmonic l*b^2:=by rw [←heq];positivity
  have hDual:=realEnergyC_dual c hc0 hc1 y b
  have hYn:0≤ realNorm y:=by unfold realNorm;positivity
  have hEy:=mul_nonneg he.le hYn
  rw [norm_split,energyC_split]
  change (1-e)*(a^2+realNorm y+b^2)≤ a^2-2*c*a*b+(l+2-c:ℝ)*b^2+realEnergyC c y+realNorm y-2*c*b*∑i,y i
  nlinarith only [hbd,hDual,hEy]

theorem five_large_scalar {n:ℕ}(hn:31≤ n)(c:ℝ)(hc0:-81/100≤ c)(hc1:c≤ 31/100):
    1-(87/100:ℝ)/(n:ℝ)≤ naturalBeta (n-1) c:=by
  obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le (show 3≤ n by omega)
  have hl':28≤ l:=by omega
  have hEq:n-1=l+2:=by omega
  have hnEq:n=l+3:=by omega
  rw [hEq,hnEq]
  push_cast
  apply naturalBeta_bound_of_form _ _ (by omega)
  intro v
  rw [naturalEnergyC_parts,naturalNorm_parts]
  have h1:=five_large_lower_real hl' c hc0 hc1 (fun i=>(v i).re)
  have h2:=five_large_lower_real hl' c hc0 hc1 (fun i=>(v i).im)
  linarith

theorem five_large_endpoints {n:ℕ}(hn:31≤ n):
    1-(87/100:ℝ)/(n:ℝ)≤ min (naturalBeta (n-1) a5) (naturalBeta (n-1) (-b5)):=by
  have hA:=a5_bounds
  have hB:=b5_eq
  exact le_min (five_large_scalar hn a5 (by linarith) (by linarith))
    (five_large_scalar hn (-b5) (by linarith) (by linarith))

#print axioms five_large_endpoints
end
end Pancake
