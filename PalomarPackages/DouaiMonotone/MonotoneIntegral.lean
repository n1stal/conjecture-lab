module
public import MonotoneFarey
@[expose] public section
open Finset Polynomial DouaiStellar DouaiStar DouaiBarycentric
namespace DouaiSharp
noncomputable def massZ (H:ℤ[X]):ℤ:=∑i∈H.support,H.coeff i
noncomputable def firstZ (H:ℤ[X]):ℤ:=∑i∈H.support,H.coeff i*(i:ℤ)
noncomputable def secondZ (H:ℤ[X]):ℤ:=∑i∈H.support,H.coeff i*(i:ℤ)^2
theorem massZ_eq(H:ℤ[X]):(massZ H:ℚ)=hMass H:=by simp [massZ,hMass]
theorem firstZ_eq(H:ℤ[X]):(firstZ H:ℚ)=∑i∈H.support,(H.coeff i:ℚ)*(i:ℚ):=by simp [firstZ]
theorem centeredZ_eq(H:ℤ[X])(n:ℕ):centeredSecondMoment H n=
    (secondZ H:ℚ)-(n:ℚ)*(firstZ H:ℚ)+(n:ℚ)^2/4*(massZ H:ℚ):=by
  simp only [centeredSecondMoment,secondZ,firstZ,massZ,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i hi;ring
theorem integral_data {k:ℕ}(P:ReflexiveHV (Dim k))(H:ℤ[X])(h:IsEhrhartNumerator P H):
   ∃W B C:ℤ, W=2*B ∧ ((k+2:ℕ):ℤ)*massZ H=2*C ∧ 0<massZ H ∧
   (W:ℝ)/(massZ H:ℝ)=12*((centeredSecondMoment H (k+2):ℝ)/(hMass H:ℝ)-(k+2:ℝ)/12):=by
  let n:=k+2
  have fm:=ehrhartNumerator_firstMoment P h
  rw [←firstZ_eq,←massZ_eq] at fm
  have fm':(n:ℚ)*(massZ H:ℚ)=2*(firstZ H:ℚ):=by dsimp [n];push_cast;linarith
  have fi:(n:ℤ)*massZ H=2*firstZ H:=by exact_mod_cast fm'
  let B:=6*secondZ H-(3*(n:ℤ)+1)*firstZ H
  refine ⟨2*B,B,firstZ H,rfl,fi,?_,?_⟩
  · have mp:=(ehrhart_variance_excess P H h).1
    rw [←massZ_eq] at mp
    exact_mod_cast mp
  · have hm:=centeredZ_eq H n
    have mp:=(ehrhart_variance_excess P H h).1
    rw [←massZ_eq] at mp ⊢
    have mp':0<(massZ H:ℝ):=by exact_mod_cast mp
    have hm':(centeredSecondMoment H n:ℝ)=
        (secondZ H:ℝ)-(n:ℝ)*(firstZ H:ℝ)+(n:ℝ)^2/4*(massZ H:ℝ):=by rw [hm];push_cast;rfl
    have fe:(n:ℝ)*(massZ H:ℝ)=2*(firstZ H:ℝ):=by exact_mod_cast fi
    change ((2*B:ℤ):ℝ)/(↑(massZ H):ℝ)=12*((centeredSecondMoment H n:ℝ)/(↑((massZ H:ℤ):ℚ):ℝ)-(k+2:ℝ)/12)
    push_cast
    rw [hm'];dsimp [B];push_cast
    have en:(k:ℝ)+2=(n:ℝ):=by dsimp [n];push_cast;rfl
    rw [en]
    field_simp
    nlinarith only [fe,congrArg (·*(n:ℝ)) fe]
end DouaiSharp
#print axioms DouaiSharp.integral_data
