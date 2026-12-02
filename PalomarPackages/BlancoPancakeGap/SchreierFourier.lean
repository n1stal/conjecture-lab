module

public import PancakeNaturalGeneral
public import PancakeGapSpec

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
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
variable {m n:ℕ} [NeZero m]
set_option maxHeartbeats 350000

def schrCoeff (f:SchreierState m n→ℂ) (r:ZMod m) (i:Fin n):ℂ :=
  (m:ℂ)⁻¹ * ∑ c:ZMod m,root (-r*c)*f (i,c)

def schrInner (f g:SchreierState m n→ℂ):ℂ :=
  ∑ s:Fin n×ZMod m,conj (f s)*g s

theorem schr_expand (f:SchreierState m n→ℂ) (s:SchreierState m n):
    (∑r:ZMod m,schreierChar r (schrCoeff f r) s)=f s:=by
  rcases s with ⟨i,b⟩
  unfold SchreierState at f
  unfold schreierChar schrCoeff
  change (∑r:ZMod m,root (r*b)*((m:ℂ)⁻¹*∑c:ZMod m,root (-r*c)*f (i,c)))=f (i,b)
  have he (c r:ZMod m):root (r*b)*(root (-r*c)*f (i,c)) =
      root ((b-c)*r)*f (i,c):=by
    rw [←mul_assoc,←root_add]
    congr 2
    ring
  have hex (r:ZMod m):root (r*b)*((m:ℂ)⁻¹*∑c:ZMod m,root (-r*c)*f (i,c)) =
      (m:ℂ)⁻¹*∑c:ZMod m,root ((b-c)*r)*f (i,c):=by
    calc
      _ = (m:ℂ)⁻¹*(root (r*b)*∑c:ZMod m,root (-r*c)*f (i,c)) := by ring
      _ = _ := congrArg (fun z:ℂ=>(m:ℂ)⁻¹*z) (by
        rw [mul_sum]
        exact sum_congr rfl (fun c _=>he c r))
  have hm:(m:ℂ)≠0:=by exact_mod_cast NeZero.ne m
  calc
    _ = ∑r:ZMod m,(m:ℂ)⁻¹*∑c:ZMod m,root ((b-c)*r)*f (i,c) := sum_congr rfl (fun r _=>hex r)
    _ = (m:ℂ)⁻¹*(∑r:ZMod m,∑c:ZMod m,root ((b-c)*r)*f (i,c)) := (mul_sum _ _ _).symm
    _ = (m:ℂ)⁻¹*(∑c:ZMod m,∑r:ZMod m,root ((b-c)*r)*f (i,c)) := by rw [sum_comm]
    _ = (m:ℂ)⁻¹*(∑c:ZMod m,(if b=c then (m:ℂ) else 0)*f (i,c)) := by
      apply congrArg (fun z:ℂ=>(m:ℂ)⁻¹*z)
      apply sum_congr rfl
      intro c hc
      rw [←sum_mul,sum_root_mul]
      simp only [sub_eq_zero]
    _ = f (i,b) := by simp [hm]

theorem schr_char_inner (r t:ZMod m)(u v:Fin n→ℂ):
    schrInner (schreierChar r u) (schreierChar t v)=
      if t=r then (m:ℂ)*∑i,conj (u i)*v i else 0:=by
  unfold schrInner
  rw [Fintype.sum_prod_type]
  simp only [schreierChar,map_mul,←root_neg]
  have he (i:Fin n)(c:ZMod m):
      (root (-(r*c))*conj (u i))*(root (t*c)*v i)=
      root ((t-r)*c)*(conj (u i)*v i):=by
    rw [show (root (-(r*c))*conj (u i))*(root (t*c)*v i)=
      (root (-(r*c))*root (t*c))*(conj (u i)*v i) by ring,←root_add]
    congr 2
    ring
  simp_rw [he,←sum_mul,sum_root_mul,sub_eq_zero]
  split_ifs with h
  · rw [mul_sum]
  · simp

theorem schr_inner_sum_left {I:Type*}[Fintype I](f:I→SchreierState m n→ℂ)(g:SchreierState m n→ℂ):
    schrInner (fun s=>∑i,f i s) g=∑i,schrInner (f i) g:=by
  unfold schrInner
  simp_rw [map_sum,sum_mul]
  rw [sum_comm]

theorem schr_inner_sum_right {I:Type*}[Fintype I](f:SchreierState m n→ℂ)(g:I→SchreierState m n→ℂ):
    schrInner f (fun s=>∑i,g i s)=∑i,schrInner f (g i):=by
  unfold schrInner
  simp_rw [mul_sum]
  rw [sum_comm]

def reversedCoeff (f:SchreierState m n→ℂ)(r:ZMod m)(i:Fin n):ℂ:=schrCoeff f r i.rev

theorem schr_expand_rev (f:SchreierState m n→ℂ)(s:SchreierState m n):
    f s=∑r:ZMod m,schreierChar r (fun i=>reversedCoeff f r i.rev) s:=by
  simp only [reversedCoeff,Fin.rev_rev]
  exact (schr_expand f s).symm

omit [NeZero m] in
theorem schrLap_sum {I:Type*}[Fintype I](f:I→SchreierState m n→ℂ)(s:SchreierState m n):
    schreierLap (fun s=>∑i,f i s) s=∑i,schreierLap (f i) s:=by
  unfold schreierLap
  have h (k:Fin n): (∑i,f i s)-( (∑i,f i (schreierFlip k 1 s))+
      (∑i,f i (schreierFlip k (-1) s)) )/2 =
      ∑i,(f i s-(f i (schreierFlip k 1 s)+f i (schreierFlip k (-1) s))/2):=by
    rw [←sum_add_distrib, sum_div, ←sum_sub_distrib]
  simp_rw [h]
  rw [sum_comm]

theorem schrLap_rev (r:ZMod m)(v:Fin n→ℂ)(s:SchreierState m n):
    schreierLap (schreierChar r (fun i=>v i.rev)) s=
      schreierChar r (fun i=>naturalMat (root r).re v i.rev) s:=by
  rw [schreierChar_lap]
  unfold schreierChar
  have h:=revOnePos_natural (root r).re v s.1.rev
  simpa only [Fin.rev_rev] using congrArg (fun z=>root (r*s.2)*z) h

theorem schrInner_rev_expansion (u v:ZMod m→Fin n→ℂ):
    schrInner (fun s=>∑r:ZMod m,schreierChar r (fun i=>u r i.rev) s)
      (fun s=>∑r:ZMod m,schreierChar r (fun i=>v r i.rev) s)=
      (m:ℂ)*∑r:ZMod m,∑i:Fin n,conj (u r i)*v r i:=by
  rw [schr_inner_sum_left]
  simp_rw [schr_inner_sum_right,schr_char_inner,sum_ite_eq',mem_univ,ite_true,←mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  exact Fintype.sum_equiv Fin.revPerm _ _ (by intro i; rfl)

theorem schreierNorm_fourier (f:SchreierState m n→ℂ):
    schreierNorm f=(m:ℝ)*∑r:ZMod m,naturalNorm (reversedCoeff f r):=by
  have h:(schrInner f f).re=schreierNorm f:=by
    unfold schrInner schreierNorm
    simp [Complex.re_sum,Complex.mul_re,Complex.normSq_apply]
  rw [←h]
  have hf:f=fun s=>∑r:ZMod m,schreierChar r (fun i=>reversedCoeff f r i.rev) s:=funext (schr_expand_rev f)
  conv_lhs=>rw[hf]
  rw [schrInner_rev_expansion]
  unfold naturalNorm
  simp [Complex.mul_re,Complex.re_sum]

theorem schreierEnergy_fourier (f:SchreierState m n→ℂ):
    schreierEnergy f=(m:ℝ)*∑r:ZMod m,naturalEnergy (root r).re (reversedCoeff f r):=by
  change (schrInner f (schreierLap f)).re=_
  have hf:f=fun s=>∑r:ZMod m,schreierChar r (fun i=>reversedCoeff f r i.rev) s:=funext (schr_expand_rev f)
  have hL:schreierLap f=fun s=>∑r:ZMod m,
      schreierChar r (fun i=>naturalMat (root r).re (reversedCoeff f r) i.rev) s:=by
    conv_lhs=>rw[hf]
    funext s
    rw [schrLap_sum]
    simp_rw [schrLap_rev]
  rw [hL]
  conv_lhs=>arg 1;arg 1;rw[hf]
  rw [schrInner_rev_expansion]
  unfold naturalEnergy
  simp [Complex.mul_re,Complex.re_sum]

theorem schr_zero_mean (f:SchreierState m n→ℂ)(hm:schreierMean f=0):
    ∑i,reversedCoeff f 0 i=0:=by
  unfold SchreierState at f
  unfold schreierMean at hm
  change (∑s:Fin n×ZMod m,f s)=0 at hm
  rw [Fintype.sum_prod_type] at hm
  unfold reversedCoeff schrCoeff
  simp only [neg_zero,zero_mul,root_zero,one_mul,←mul_sum]
  have he:(∑i:Fin n,∑c:ZMod m,f (i.rev,c))=∑i:Fin n,∑c:ZMod m,f (i,c):=
    Fintype.sum_equiv Fin.revPerm _ _ (by intro i; rfl)
  rw [he,hm,mul_zero]

theorem schreier_lower_all (t:ℝ)(ht:t≤1)
    (h:∀r:ZMod m,r≠0→t≤naturalBeta n (root r).re)
    (f:SchreierState m n→ℂ)(hm:schreierMean f=0):
    t*schreierNorm f≤schreierEnergy f:=by
  rw [schreierNorm_fourier,schreierEnergy_fourier,←mul_assoc,mul_comm t, mul_assoc,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro r hr
  by_cases hz:r=0
  · subst r
    simp only [root_zero,Complex.one_re]
    exact (mul_le_mul_of_nonneg_right ht (naturalNorm_nonnegative _)).trans
      (by rw[one_mul]; exact natural_unsigned_gap _ (schr_zero_mean f hm))
  · exact (mul_le_mul_of_nonneg_right (h r hz) (naturalNorm_nonnegative _)).trans (naturalBeta_lower _ _)

#print axioms schreier_lower_all
end
end Pancake
