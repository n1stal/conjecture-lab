module
public import ChartSpan

@[expose] public section
open Matrix Finset Complex SongChen
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem quad_rotate (M H:Matrix A A ℂ) (x:A→ℂ) :
    quad H (M*ᵥx)=quad (Mᴴ*H*M) x := by
  simp [quad_eq_dot,star_mulVec,mulVec_mulVec,←dotProduct_mulVec,vecMul_vecMul,mul_assoc]
theorem trace_rotate (U:unitary (Matrix A A ℂ)) (N:Matrix A A ℂ) :
    ((U:Matrix A A ℂ)ᴴ*N*U).trace=N.trace := by
  have hu : (U:Matrix A A ℂ)*(U:Matrix A A ℂ)ᴴ=1 := U.property.2
  rw [trace_mul_cycle]; simp [hu,Matrix.mul_assoc]
theorem rotated_quad_mul (U:unitary (Matrix A A ℂ)) (M N:Matrix A A ℂ) :
    correctedMean (fun x=>quad M ((U:Matrix A A ℂ)*ᵥx)*quad N ((U:Matrix A A ℂ)*ᵥx))=
      M.trace*N.trace+(M*N).trace := by
  simp only [quad_rotate,correctedMean_quad_mul,trace_rotate]
  have hu : (U:Matrix A A ℂ)*(U:Matrix A A ℂ)ᴴ=1 := U.property.2
  have hs : (U:Matrix A A ℂ)ᴴ*M*U*((U:Matrix A A ℂ)ᴴ*N*U)=
      (U:Matrix A A ℂ)ᴴ*(M*N)*U := by
    calc
      _=(U:Matrix A A ℂ)ᴴ*(M*((U:Matrix A A ℂ)*(U:Matrix A A ℂ)ᴴ)*N)*U := by simp [mul_assoc]
      _=_ := by rw [hu,mul_one]
  rw [hs,trace_rotate]

theorem mean_four_contracted (U:unitary (Matrix A A ℂ)) (q:A×B→ℂ) (i k:A) (a b:B) :
    correctedMean (fun y=>
      let x: A→ℂ := (U:Matrix A A ℂ)*ᵥy
      (x i*conj (x k))*(conj (colForm q a x)*colForm q b x)) =
      (if i=k then 1 else 0)*(∑r,q (r,a)*conj (q (r,b)))+q (i,a)*conj (q (k,b)) := by
  let M : Matrix A A ℂ := Matrix.single k i 1
  let N : Matrix A A ℂ := fun r s=>q (r,a)*conj (q (s,b))
  have qm (x:A→ℂ) : quad M x=x i*conj (x k) := by
    simp [M,quad,Matrix.single_apply,ite_and,mul_ite,ite_mul,mul_comm]
  have qn (x:A→ℂ) : quad N x=conj (colForm q a x)*colForm q b x := by
    simp only [N,quad,colForm,map_sum,map_mul,Complex.conj_conj,sum_mul,mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro s _; ring
  have mt : M.trace=if i=k then 1 else 0 := by
    by_cases hk:i=k
    · subst k; simp [M,trace_single_eq_same]
    · simp [M,trace_single_eq_of_ne k i (1:ℂ) (Ne.symm hk),hk]
  have nt : N.trace=∑r,q (r,a)*conj (q (r,b)) := rfl
  have pt : (M*N).trace=q (i,a)*conj (q (k,b)) := by
    change ((single k i (1:ℂ))*N).trace=_;rw [trace_single_mul,one_smul]
  simpa only [qm,qn,mt,nt,pt] using rotated_quad_mul U M N

def wedge (f:B→ℂ) (j k:B) : B→ℂ := f j • Pi.single k 1 - f k • Pi.single j 1
theorem wedge_gram (f:B→ℂ) (a b:B) :
    (∑j,∑k,wedge f j k a * conj (wedge f j k b))=
      2*((if a=b then 1 else 0)*(∑j,conj (f j)*f j)-conj (f a)*f b) := by
  classical
  simp only [wedge,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,map_sub,map_mul,
    apply_ite (starRingEnd ℂ),map_one,map_zero,sub_mul,mul_sub,sum_sub_distrib,ite_mul,mul_ite,
    mul_zero,zero_mul,mul_one,one_mul]
  by_cases h:a=b
  · subst b; simp [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_comm]; ring
  · simp [h,Ne.symm h,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq]; ring

theorem chart_std_q (q:A×B→ℂ) (x:A→ℂ) (j k:B) :
    chart q j x (Pi.single k 1)=prodVec x (wedge (fun b=>colForm q b x) j k) := by
  simp only [chart,wedge,contraction_single]

end
end PPTBoundary
