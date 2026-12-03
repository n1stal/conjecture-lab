module
public import FiniteChartMoments
public import HoloPolynomial

@[expose] public section
open Finset Complex Matrix PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1100000
variable {K Ω:Type*}[Fintype K][DecidableEq K][Fintype Ω]

theorem covariance_eq_sum (z:Ω→K→ℂ):
    covariance z=((Fintype.card Ω:ℝ)⁻¹) •∑x,dyad (z x) (z x):=by
  ext i j
  unfold covariance
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul,dyad,Matrix.vecMulVec_apply,
    Pi.star_apply,Complex.star_def,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem covariance_psd (z:Ω→K→ℂ):(covariance z).PosSemidef:=by
  rw [covariance_eq_sum]
  exact (Matrix.posSemidef_sum univ (fun x _=>Matrix.posSemidef_vecMulVec_self_star (z x))).smul (by positivity)

theorem covariance_mean_trace (H:Matrix K K ℂ)(z:Ω→K→ℂ):
    (H*covariance z).trace=𝔼 x,ses H (z x) (z x):=by
  rw [covariance_eq_sum,Fintype.expect_eq_sum_div_card]
  simp only [Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,
    QubitCollar.trace_mul_d,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
abbrev ChartSample(A B:Type*):=(A→NoiseΩ)×(B→NoiseΩ)×(B→NoiseΩ)

def chartColumn (q:A×B→ℂ)(b:B):A→ℂ:=fun a=>conj (q (a,b))
def chartAlpha (q:A×B→ℂ)(x:A→NoiseΩ):B→ℂ:=
  fun b=>noiseLinear (chartColumn q b) x

/-- First family of actual product vectors orthogonal to q. -/
def finiteChartA (q:A×B→ℂ)(s:ChartSample A B):A×B→ℂ:=
  prodVec (noiseVec s.1) (alternatingTail (chartAlpha q s.1) s.2.1 s.2.2)

def reducedA (q:A×B→ℂ):Matrix A A ℂ:=
  fun i k=>∑b,q (i,b)*conj (q (k,b))

def reducedB (q:A×B→ℂ):Matrix B B ℂ:=
  fun j l=>∑a,q (a,j)*conj (q (a,l))

theorem linf_chartAlpha (q:A×B→ℂ)(x:A→NoiseΩ)(v:B→ℂ):
    linf q (prodVec (noiseVec x) v)=∑b,chartAlpha q x b*v b:=by
  simp only [linf,dotProduct,Pi.star_apply,Complex.star_def,prodVec,Fintype.sum_prod_type,
    chartAlpha,chartColumn,noiseLinear]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  ring

theorem finiteChartA_orthogonal (q:A×B→ℂ)(s:ChartSample A B):
    linf q (finiteChartA q s)=0:=by
  unfold finiteChartA
  rw [linf_chartAlpha]
  let a:=chartAlpha q s.1
  change (∑b,a b*alternatingTail a s.2.1 s.2.2 b)=0
  have e:(∑b,a b*alternatingTail a s.2.1 s.2.2 b)=
      (∑b,noiseLinear a s.2.1*(a b*noiseVec s.2.2 b))-
      (∑b,noiseLinear a s.2.2*(a b*noiseVec s.2.1 b)):=by
    rw [←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold alternatingTail
    ring
  rw [e,←Finset.mul_sum,←Finset.mul_sum]
  change noiseLinear a s.2.1*noiseLinear a s.2.2-
    noiseLinear a s.2.2*noiseLinear a s.2.1=0
  ring

theorem finiteChartA_product (q:A×B→ℂ)(s:ChartSample A B):
    ∃u:A→ℂ,∃v:B→ℂ,finiteChartA q s=prodVec u v:=
  ⟨noiseVec s.1,alternatingTail (chartAlpha q s.1) s.2.1 s.2.2,rfl⟩

theorem reducedB_trace (q:A×B→ℂ):(∑b,reducedB q b b)=(SchmidtTwo.mass q:ℂ):=by
  unfold reducedB SchmidtTwo.mass
  rw [Finset.sum_comm]
  simp only [Complex.mul_conj,Complex.ofReal_sum,Fintype.sum_prod_type]

theorem alpha_two_cov (q:A×B→ℂ)(i k:A)(j l:B):
    (𝔼 x:(A→NoiseΩ),noiseVec x i*conj (noiseVec x k)*
      (chartAlpha q x l*conj (chartAlpha q x j)))=
      (if i=k then (1:ℂ) else 0)*reducedB q j l+q (i,j)*conj (q (k,l)):=by
  unfold chartAlpha
  rw [noise_fourth_lin_cov]
  unfold chartColumn reducedB
  simp only [Complex.conj_conj]
  have e:(∑r,conj (q (r,l))*q (r,j))=∑r,q (r,j)*conj (q (r,l)):=by
    apply sum_congr rfl
    intro r _
    ring
  rw [e]
  ring

theorem alpha_trace_cov (q:A×B→ℂ)(i k:A):
    (𝔼 x:(A→NoiseΩ),noiseVec x i*conj (noiseVec x k)*
      (∑b,chartAlpha q x b*conj (chartAlpha q x b)))=
      (if i=k then (1:ℂ) else 0)*(SchmidtTwo.mass q:ℂ)+reducedA q i k:=by
  simp_rw [Finset.mul_sum,expect_sum_swap_complex,alpha_two_cov,Finset.sum_add_distrib,←Finset.mul_sum,
    reducedB_trace]
  rfl

/-- Full exact covariance formula in physical product coordinates.
It also holds for nonunit q, with its squared norm as scalar mass. -/
theorem finiteChartA_cov_entry (q:A×B→ℂ)(i k:A)(j l:B):
    covariance (finiteChartA q) (i,j) (k,l)=
      2*(((if i=k then (1:ℂ) else 0)*(if j=l then 1 else 0))*(SchmidtTwo.mass q:ℂ)+
      (if j=l then 1 else 0)*reducedA q i k-
      (if i=k then 1 else 0)*reducedB q j l-q (i,j)*conj (q (k,l))):=by
  unfold covariance
  rw [expect_prod_complex]
  have e(x:A→NoiseΩ)(p:(B→NoiseΩ)×(B→NoiseΩ)):
      finiteChartA q (x,p) (i,j)*conj (finiteChartA q (x,p) (k,l))=
      (noiseVec x i*conj (noiseVec x k))*
        (alternatingTail (chartAlpha q x) p.1 p.2 j*
          conj (alternatingTail (chartAlpha q x) p.1 p.2 l)):=by
    simp only [finiteChartA,prodVec,map_mul]
    ring
  simp_rw [e,←Finset.mul_expect,alternatingTail_cov]
  have f(x:A→NoiseΩ):noiseVec x i*conj (noiseVec x k)*
      (2*((∑r,chartAlpha q x r*conj (chartAlpha q x r))*(if j=l then 1 else 0)-
       conj (chartAlpha q x j)*chartAlpha q x l))=
      2*((if j=l then (1:ℂ) else 0)*
        (noiseVec x i*conj (noiseVec x k)*(∑r,chartAlpha q x r*conj (chartAlpha q x r)))-
        noiseVec x i*conj (noiseVec x k)*(chartAlpha q x l*conj (chartAlpha q x j))):=by ring
  simp_rw [f]
  rw [←Finset.mul_expect,Finset.expect_sub_distrib,←Finset.mul_expect,alpha_trace_cov,alpha_two_cov]
  ring

def swapVector (q:A×B→ℂ):B×A→ℂ:=fun p=>q (p.2,p.1)
def finiteChartB (q:A×B→ℂ)(s:ChartSample B A):A×B→ℂ:=
  swapVector (finiteChartA (swapVector q) s)

theorem swapVector_mass (q:A×B→ℂ):SchmidtTwo.mass (swapVector q)=SchmidtTwo.mass q:=by
  unfold SchmidtTwo.mass
  simp only [swapVector,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem swapVector_linf (q v:A×B→ℂ):
    linf (swapVector q) (swapVector v)=linf q v:=by
  simp only [linf,dotProduct,Pi.star_apply,Complex.star_def,swapVector,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem finiteChartB_orthogonal (q:A×B→ℂ)(s:ChartSample B A):
    linf q (finiteChartB q s)=0:=by
  have e:=finiteChartA_orthogonal (swapVector q) s
  rw [←swapVector_linf]
  exact e

theorem finiteChartB_product (q:A×B→ℂ)(s:ChartSample B A):
    ∃u:A→ℂ,∃v:B→ℂ,finiteChartB q s=prodVec u v:=by
  obtain ⟨u,v,e⟩:=finiteChartA_product (swapVector q) s
  refine ⟨v,u,?_⟩
  unfold finiteChartB
  rw [e]
  funext p
  simp [swapVector,prodVec,mul_comm]

/-- Both product-chart covariances cover the entire rank-one
orthogonal complement, including product and singular orientations. -/
theorem finiteChart_covariance_sum (q:A×B→ℂ):
    covariance (finiteChartA q)+covariance (finiteChartB q)=
      (4:ℝ) •((SchmidtTwo.mass q) •(1:Matrix (A×B) (A×B) ℂ)-dyad q q):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.add_apply]
  have b:covariance (finiteChartB q) (i,j) (k,l)=
      covariance (finiteChartA (swapVector q)) (j,i) (l,k):=rfl
  rw [b,finiteChartA_cov_entry,finiteChartA_cov_entry,swapVector_mass]
  simp only [reducedA,reducedB,swapVector,Matrix.smul_apply,Complex.real_smul,Matrix.sub_apply,
    dyad,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,Matrix.one_apply]
  by_cases hi:i=k <;> by_cases hj:j=l <;> simp [hi,hj,Prod.ext_iff] <;> ring

#print axioms covariance_psd
#print axioms covariance_mean_trace
#print axioms finiteChartA_cov_entry
#print axioms finiteChart_covariance_sum
end
end SchmidtCollar
