module
public import FiniteIidWick
public import FinitePositiveCovariance

@[expose] public section
open Finset Complex Matrix PPTBoundary
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I][DecidableEq I]

def noiseLinear (a:I→ℂ)(x:I→NoiseΩ):ℂ:=∑i,a i*noiseVec x i

theorem noise_lin_coord_cov (a:I→ℂ)(j:I):
    (𝔼 x:(I→NoiseΩ),noiseLinear a x*conj (noiseVec x j))=a j:=by
  unfold noiseLinear
  simp_rw [Finset.sum_mul,expect_sum_swap_complex,mul_assoc,←Finset.mul_expect,noise_iid_second]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem noise_coord_lin_cov (a:I→ℂ)(j:I):
    (𝔼 x:(I→NoiseΩ),noiseVec x j*conj (noiseLinear a x))=conj (a j):=by
  have e:=congrArg conj (noise_lin_coord_cov a j)
  rw [expect_conj] at e
  simpa [map_mul,Complex.conj_conj,mul_comm] using e

theorem noise_lin_cov (a b:I→ℂ):
    (𝔼 x:(I→NoiseΩ),noiseLinear a x*conj (noiseLinear b x))=
      ∑i,a i*conj (b i):=by
  simp only [noiseLinear,Finset.sum_mul]
  -- Preserve the second linear expression as a single factor.
  change (𝔼 x,∑i,(a i*noiseVec x i)*conj (noiseLinear b x))=_
  rw [expect_sum_swap_complex]
  apply sum_congr rfl
  intro i _
  rw [show (fun x=>(a i*noiseVec x i)*conj (noiseLinear b x))=
      (fun x=>a i*(noiseVec x i*conj (noiseLinear b x))) by funext x;ring,
    ←Finset.mul_expect,noise_coord_lin_cov]

/-- Wick contraction with two coordinate factors and two arbitrary
linear forms. This is the exact finite fourth moment. -/
theorem noise_fourth_lin_cov (a b:I→ℂ)(i k:I):
    (𝔼 x:(I→NoiseΩ),noiseVec x i*conj (noiseVec x k)*
       (noiseLinear a x*conj (noiseLinear b x)))=
      (if i=k then (1:ℂ) else 0)*(∑r,a r*conj (b r))+a k*conj (b i):=by
  have e:(𝔼 x:(I→NoiseΩ),noiseVec x i*conj (noiseVec x k)*
       (noiseLinear a x*conj (noiseLinear b x)))=
      ∑r,∑s,a r*conj (b s)*(𝔼 x,noiseVec x i*conj (noiseVec x k)*noiseVec x r*conj (noiseVec x s)):=by
    unfold noiseLinear
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [expect_sum_swap_complex]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    rw [expect_sum_swap_complex]
    apply sum_congr rfl
    intro s _
    rw [Finset.mul_expect]
    apply expect_congr rfl
    intro x _
    ring
  rw [e]
  simp_rw [noise_iid_fourth,mul_add,Finset.sum_add_distrib]
  have e1:(∑r,∑s,a r*conj (b s)*(if i=k ∧ r=s then (1:ℂ) else 0))=
      (if i=k then (1:ℂ) else 0)*∑r,a r*conj (b r):=by
    by_cases hi:i=k
    · simp [hi,mul_ite,Finset.sum_ite_eq,Finset.mem_univ]
    · simp [hi]
  have e2:(∑r,∑s,a r*conj (b s)*(if i=s ∧ r=k then (1:ℂ) else 0))=a k*conj (b i):=by
    simp only [mul_ite,mul_one,mul_zero]
    have f(r:I):(∑s,if i=s ∧ r=k then a r*conj (b s) else 0)=
        if r=k then a r*conj (b i) else 0:=by
      by_cases hr:r=k <;> simp [hr,Finset.sum_ite_eq,Finset.mem_univ]
    simp_rw [f]
    simp
  rw [e1,e2]

theorem expect_pair_mul {X Y:Type*}[Fintype X][Fintype Y](f:X→ℂ)(g:Y→ℂ):
    (𝔼 p:X×Y,f p.1*g p.2)=(𝔼 x,f x)*(𝔼 y,g y):=by
  rw [expect_prod_complex,Finset.expect_mul_expect]

def alternatingTail (a:I→ℂ)(y z:I→NoiseΩ)(j:I):ℂ:=
  noiseLinear a y*noiseVec z j-noiseLinear a z*noiseVec y j

/-- Exact conditional covariance of the alternating two-vector tail
in the product chart of a rank-one hole. -/
theorem alternatingTail_cov (a:I→ℂ)(j l:I):
    (𝔼 p:(I→NoiseΩ)×(I→NoiseΩ),alternatingTail a p.1 p.2 j*conj (alternatingTail a p.1 p.2 l))=
     2*((∑r,a r*conj (a r))*(if j=l then 1 else 0)-conj (a j)*a l):=by
  have e(y z:I→NoiseΩ):alternatingTail a y z j*conj (alternatingTail a y z l)=
      ((noiseLinear a y*conj (noiseLinear a y))*(noiseVec z j*conj (noiseVec z l))+
       (noiseVec y j*conj (noiseVec y l))*(noiseLinear a z*conj (noiseLinear a z)))-
      ((noiseLinear a y*conj (noiseVec y l))*(noiseVec z j*conj (noiseLinear a z))+
       (noiseVec y j*conj (noiseLinear a y))*(noiseLinear a z*conj (noiseVec z l))):=by
    simp only [alternatingTail,map_sub,map_mul]
    ring
  simp_rw [e]
  simp only [expect_sub_distrib,expect_add_distrib]
  rw [expect_pair_mul (fun y=>noiseLinear a y*conj (noiseLinear a y)) (fun z=>noiseVec z j*conj (noiseVec z l)),
      expect_pair_mul (fun y=>noiseVec y j*conj (noiseVec y l)) (fun z=>noiseLinear a z*conj (noiseLinear a z)),
      expect_pair_mul (fun y=>noiseLinear a y*conj (noiseVec y l)) (fun z=>noiseVec z j*conj (noiseLinear a z)),
      expect_pair_mul (fun y=>noiseVec y j*conj (noiseLinear a y)) (fun z=>noiseLinear a z*conj (noiseVec z l))]
  simp only [noise_lin_cov,noise_iid_second,noise_lin_coord_cov,noise_coord_lin_cov]
  ring

#print axioms noise_fourth_lin_cov
#print axioms alternatingTail_cov
end
end SchmidtCollar
