module
public import FiniteHoleMargin

@[expose] public section
open Finset Complex Matrix PPTBoundary QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 900000

theorem moment_linear_margin (d:ℕ)(b F Q T:ℝ)(hb:0≤b)(hF:0≤F)(hT:0≤T)
    (hQ:b^2*F≤Q)
    (h:(1/4:ℝ)^(2*d)*Q≤(52:ℝ)^(4*d)*T^2):
    (1/4:ℝ)^d*b*Real.sqrt F≤(52:ℝ)^(2*d)*T:=by
  have e:(1/4:ℝ)^(2*d)*(b^2*F)≤(52:ℝ)^(4*d)*T^2:=
    (mul_le_mul_of_nonneg_left hQ (by positivity)).trans h
  have eq:( (1/4:ℝ)^d*b*Real.sqrt F)^2=(1/4:ℝ)^(2*d)*(b^2*F):=by
    rw [mul_pow,mul_pow,Real.sq_sqrt hF,←pow_mul,Nat.mul_comm d 2]
    ring
  have eq2:((52:ℝ)^(2*d)*T)^2=(52:ℝ)^(4*d)*T^2:=by
    rw [mul_pow,←pow_mul,show 2*d*2=4*d by omega]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rwa [eq,eq2]

variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

def relativeProductPositive (q:A×B→ℂ)(H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀a:A→ℂ,∀b:B→ℂ,linf q (prodVec a b)=0→0≤(ses H (prodVec a b) (prodVec a b)).re

theorem hole_chart_pairing_nonneg (q:A×B→ℂ)(H:Matrix (A×B) (A×B) ℂ)
    (hp:relativeProductPositive q H):
    0≤(H*covariance (finiteChartA q)).trace.re ∧
    0≤(H*covariance (finiteChartB q)).trace.re:=by
  constructor
  · rw [covariance_mean_trace,expect_re]
    apply expect_nonneg'
    intro x
    obtain ⟨a,b,e⟩:=finiteChartA_product q x
    have h:=finiteChartA_orthogonal q x
    rw [e] at h ⊢
    exact hp a b h
  · rw [covariance_mean_trace,expect_re]
    apply expect_nonneg'
    intro x
    obtain ⟨a,b,e⟩:=finiteChartB_product q x
    have h:=finiteChartB_orthogonal q x
    rw [e] at h ⊢
    exact hp a b h

theorem hole_chart_pairing_sum (q:A×B→ℂ)(hq:SchmidtTwo.mass q=1)
    (H:Matrix (A×B) (A×B) ℂ)(hHP:H*holeProj q=H):
    (H*covariance (finiteChartA q)).trace.re+
    (H*covariance (finiteChartB q)).trace.re=4*H.trace.re:=by
  rw [←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,finiteChart_covariance_sum,hq,one_smul]
  change (H*((4:ℝ) •holeProj q)).trace.re=_
  rw [Matrix.mul_smul,hHP,Matrix.trace_smul,Complex.smul_re]
  rfl

/-- Uniform relative separable margin at an entangled rank-one hole.
The parameter t is any positive spectral gap 1-lambda_max(rho_B);
the constant depends on t but not either local dimension. -/
theorem entangled_hole_witness_margin (q:A×B→ℂ)(hq:SchmidtTwo.mass q=1)
    (t:ℝ)(ht:0≤t)(hb:((1-t) •(1:Matrix B B ℂ)-reducedB q).PosSemidef)
    (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hs:H*holeProj q=H)
    (hp:relativeProductPositive q H):
    0≤H.trace.re ∧
    (1/4:ℝ)^4*(t/2)*Real.sqrt (eFrob H)≤(52:ℝ)^8*H.trace.re:=by
  let M:=covariance (finiteChartA q)
  let N:=covariance (finiteChartB q)
  have nn:=hole_chart_pairing_nonneg q H hp
  change 0≤(H*M).trace.re ∧ 0≤(H*N).trace.re at nn
  have eq:=hole_chart_pairing_sum q hq H hs
  change (H*M).trace.re+(H*N).trace.re=4*H.trace.re at eq
  have htr:0≤H.trace.re:=by linarith [nn.1,nn.2]
  have nA:(H*M).trace.re≤4*H.trace.re:=by linarith [nn.2]
  have hM:(M-(2*t) •holeProj q).PosSemidef:=chartA_cov_lower q hq t hb
  have low:=matrix_moment_lower H M (holeProj q) hh hs (2*t) (by positivity) hM
  have gb:=finiteChartA_moment_bound q H hh (fun x=>by
    obtain ⟨a,b,e⟩:=finiteChartA_product q x
    have h:=finiteChartA_orthogonal q x
    rw [e] at h ⊢
    exact hp a b h)
  change (1/4:ℝ)^8*(H*M*H*M).trace.re≤(52:ℝ)^16*((H*M).trace.re)^2 at gb
  have ez:0≤eFrob H:=by unfold eFrob;positivity
  have h:=moment_linear_margin 4 (2*t) (eFrob H) (H*M*H*M).trace.re (H*M).trace.re
    (by positivity) ez nn.1 low (by simpa using gb)
  have e:=mul_le_mul_of_nonneg_left nA (by positivity:0≤(52:ℝ)^8)
  refine ⟨htr,?_⟩
  apply le_of_mul_le_mul_left _ (by norm_num:0<(4:ℝ))
  nlinarith only [h,e]

def swapLinear (A B:Type*):(B×A→ℂ)→ₗ[ℂ](A×B→ℂ) where
  toFun:=swapVector
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem HoloPoly_linear {I K L:Type*}[Fintype I][DecidableEq I]
    [Fintype K][DecidableEq K][Fintype L][DecidableEq L]
    {d:ℕ}{z:(I→NoiseΩ)→K→ℂ}(h:HoloPoly d z)(F:(K→ℂ)→ₗ[ℂ](L→ℂ)):
    HoloPoly d (fun x=>F (z x)):=by
  obtain ⟨c,hc,he⟩:=h
  refine ⟨fun a=>F (c a),?_,?_⟩
  · intro a ha
    apply hc
    intro eq
    exact ha (by simp [eq])
  · intro x
    change F (z x)=∑a,varMono a x •F (c a)
    rw [he,map_sum]
    simp only [map_smul]

def finiteChartBOn(q:A×B→ℂ)(x:ChartVar B A→NoiseΩ):A×B→ℂ:=
  swapVector (finiteChartAOn (swapVector q) x)

theorem chartBOn_covariance (q:A×B→ℂ):
    covariance (finiteChartBOn q)=covariance (finiteChartB q):=by
  ext i j
  unfold covariance finiteChartBOn finiteChartAOn finiteChartB
  exact Fintype.expect_equiv (chartSampleEquiv B A) _ _ (fun x=>rfl)

theorem finiteChartB_holomorphic (q:A×B→ℂ):HoloPoly 4 (finiteChartBOn q):=
  HoloPoly_linear (finiteChartA_holomorphic (swapVector q)) (swapLinear A B)

theorem finiteChartB_moment_bound (q:A×B→ℂ)(H:Matrix (A×B) (A×B) ℂ)
    (hh:H.IsHermitian)(hp:∀x:ChartSample B A,0≤(ses H (finiteChartB q x) (finiteChartB q x)).re):
    (1/4:ℝ)^8*(H*covariance (finiteChartB q)*H*covariance (finiteChartB q)).trace.re≤
      (52:ℝ)^16*((H*covariance (finiteChartB q)).trace.re)^2:=by
  have t:=covariance_full_moment (finiteChartB_holomorphic q) H hh
    (fun x=>hp (chartSampleEquiv B A x))
  rw [chartBOn_covariance] at t
  norm_num at t ⊢
  exact t

#print axioms entangled_hole_witness_margin
#print axioms finiteChartB_moment_bound
end
end SchmidtCollar
