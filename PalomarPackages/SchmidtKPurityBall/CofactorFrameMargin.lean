module
public import CofactorProjectionMoment
public import FiniteProductFrames

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1300000
variable {K:Type*}[Fintype K][DecidableEq K]

theorem cofactor_common_scale {r:ℕ}(L:Matrix (Fin r) K ℂ)(c:ℂ)(v:Fin (r+1)→K→ℂ):
    cofactorVec L (fun j=>c •v j)=c^(r+1) •cofactorVec L v:=by
  rw [←cofactorMulti_apply,MultilinearMap.map_smul_univ,cofactorMulti_apply]
  simp [RingHom.id_apply]

theorem ses_scaled_re (H:Matrix K K ℂ)(z:K→ℂ)(c:ℂ):
    (ses H (c •z) (c •z)).re=normSq c*(ses H z z).re:=by
  rw [ses_smull,ses_smulr,←mul_assoc,←Complex.normSq_eq_conj_mul_self]
  simp [Complex.mul_re]

theorem expect_prod_real {X Y:Type*}[Fintype X][Fintype Y](f:X×Y→ℝ):
    (𝔼 p,f p)=𝔼 x,𝔼 y,f (x,y):=by
  rw [←Finset.univ_product_univ,Finset.expect_product]

theorem expect_ge_fixed {X:Type*}[Fintype X](f:X→ℝ)(h:∀x,0≤f x)(x:X):
    (Fintype.card X:ℝ)⁻¹*f x≤𝔼 y,f y:=by
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=f) (fun i _=>h i) (mem_univ x)) (by positivity)

variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

def relativeCofactorPositive {r:ℕ}(q:A×B→ℂ)(L:Matrix (Fin r) (A×B) ℂ)
    (H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀v:A×B→ℂ,rankK (r+1) v→linf q v=0→L*ᵥv=0→0≤(ses H v v).re

theorem cofactor_product_nonneg {r:ℕ}{Ω:Type*}[Fintype Ω][Nonempty Ω]
    (q:A×B→ℂ)(L:Matrix (Fin r) (A×B) ℂ)(H:Matrix (A×B) (A×B) ℂ)
    (h:relativeCofactorPositive q L H)(z:Ω→A×B→ℂ)
    (hp:∀x,∃a:A→ℂ,∃b:B→ℂ,z x=prodVec a b)(ho:∀x,linf q (z x)=0)
    (s:Fin (r+1)→Ω):
    0≤(ses H (cofactorSamples L z s) (cofactorSamples L z s)).re:=by
  apply h
  · exact cofactorVec_rank L _ (fun j=>hp (s j))
  · exact cofactorVec_hole L q _ (fun j=>ho (s j))
  · exact cofactorVec_killed L _

def frameChoiceEquiv (n:ℕ)(A B:Type*):
    (Fin n→HoleFrameSample A B)≃
      (Fin n→Fin 2)×(Fin n→ChartSample A B)×(Fin n→ChartSample B A) where
  toFun x:=(fun j=>(x j).1,(fun j=>(x j).2.1,fun j=>(x j).2.2))
  invFun p:=fun j=>(p.1 j,p.2.1 j,p.2.2 j)
  left_inv x:=by funext j;rcases e:x j with ⟨c,a,b⟩;simp [e]
  right_inv p:=by rcases p with ⟨c,a,b⟩;rfl

/-- Positivity lets the cofactor expectation be restricted to the all-A
choice event. Its exact total factor, including vector scale, is 4^-k. -/
theorem cofactor_frame_restriction {r:ℕ}(q:A×B→ℂ)(L:Matrix (Fin r) (A×B) ℂ)
    (H:Matrix (A×B) (A×B) ℂ)(hp:relativeCofactorPositive q L H):
    (1/4:ℝ)^(r+1)*(H*covariance (cofactorSamples L (finiteChartA q))).trace.re≤
      (H*covariance (cofactorSamples L (holeFrameVec q))).trace.re:=by
  let n:=r+1
  let f(x:Fin n→HoleFrameSample A B):ℝ:=
    (ses H (cofactorSamples L (holeFrameVec q) x) (cofactorSamples L (holeFrameVec q) x)).re
  let g(x:Fin n→ChartSample A B):ℝ:=
    (ses H (cofactorSamples L (finiteChartA q) x) (cofactorSamples L (finiteChartA q) x)).re
  let E:=frameChoiceEquiv n A B
  let F(c:Fin n→Fin 2):ℝ:=𝔼 a:Fin n→ChartSample A B,𝔼 b:Fin n→ChartSample B A,
    f (E.symm (c,a,b))
  have hnon:∀x,0≤f x:=cofactor_product_nonneg q L H hp (holeFrameVec q)
    (holeFrameVec_product q) (holeFrameVec_orthogonal q)
  have hF:∀c,0≤F c:=by
    intro c
    unfold F
    apply expect_nonneg'
    intro a
    apply expect_nonneg'
    intro b
    exact hnon _
  have eq:(𝔼 x,f x)=𝔼 c,F c:=by
    have e:=Fintype.expect_equiv E f (fun p=>f (E.symm p)) (fun x=>by rw [Equiv.symm_apply_apply])
    rw [e,expect_prod_real]
    apply expect_congr rfl
    intro c _
    unfold F
    rw [expect_prod_real]
  let c0:Fin n→Fin 2:=fun _=>0
  have e0(a:Fin n→ChartSample A B)(b:Fin n→ChartSample B A):
      f (E.symm (c0,a,b))=(1/2:ℝ)^n*g a:=by
    have vv:(fun j=>holeFrameVec q (E.symm (c0,a,b) j))=
        fun j=>holeFrameScale •finiteChartA q (a j):=by
      funext j
      simp [E,frameChoiceEquiv,c0,holeFrameVec]
    unfold f g cofactorSamples
    rw [vv,cofactor_common_scale,ses_scaled_re,map_pow,holeFrameScale_norm]
  have F0:F c0=(1/2:ℝ)^n*(𝔼 a,g a):=by
    unfold F
    simp_rw [e0,Fintype.expect_const]
    rw [←Finset.mul_expect]
  have ccard:Fintype.card (Fin n→Fin 2)=2^n:=by simp
  have h:=expect_ge_fixed F hF c0
  rw [ccard,F0,←eq,Nat.cast_pow] at h
  norm_num at h
  have scale:((2:ℝ)^n)⁻¹*(1/2:ℝ)^n=(1/4:ℝ)^n:=by
    rw [←inv_pow,←mul_pow]
    norm_num
  change ((2:ℝ)^n)⁻¹*((1/2:ℝ)^n*(𝔼 a,g a))≤_ at h
  rw [←mul_assoc,scale] at h
  rw [covariance_mean_trace,covariance_mean_trace,expect_re,expect_re]
  exact h

def cofactorChartEquiv (n:ℕ)(A B:Type*):
    ((Fin n×ChartVar A B)→NoiseΩ)≃(Fin n→ChartSample A B) where
  toFun x:=fun j=>chartSampleEquiv A B (fun i=>x (j,i))
  invFun y:=fun p=>(chartSampleEquiv A B).symm (y p.1) p.2
  left_inv x:=by funext p;rcases p with ⟨j,i⟩;simp
  right_inv y:=by funext j;simp

def cofactorChartAOn {r:ℕ}(L:Matrix (Fin r) (A×B) ℂ)(q:A×B→ℂ)
    (x:(Fin (r+1)×ChartVar A B)→NoiseΩ):A×B→ℂ:=
  cofactorVec L (fun j=>finiteChartAOn q (fun i=>x (j,i)))

theorem cofactorChartA_cov {r:ℕ}(L:Matrix (Fin r) (A×B) ℂ)(q:A×B→ℂ):
    covariance (cofactorChartAOn L q)=covariance (cofactorSamples L (finiteChartA q)):=by
  ext i j
  unfold covariance cofactorChartAOn finiteChartAOn cofactorSamples
  exact Fintype.expect_equiv (cofactorChartEquiv (r+1) A B) _ _ (fun x=>rfl)

theorem cofactorChartA_holo {r:ℕ}(L:Matrix (Fin r) (A×B) ℂ)(q:A×B→ℂ):
    HoloPoly ((r+1)*4) (cofactorChartAOn L q):=
  cofactor_polynomial L (finiteChartAOn q) (finiteChartA_holomorphic q)

/-- Uniform relative witness margin at an arbitrary codimension-k
orthogonal hole containing a unit vector whose reduced maximum
eigenvalue is ≤1-t. All operators are literal physical matrices. -/
theorem entangled_cofactor_margin {r:ℕ}(q:A×B→ℂ)(hq:mass q=1)
    (L:Matrix (Fin r) (A×B) ℂ)(hL:L*holeProj q=L)(hLL:L*Lᴴ=1)
    (t:ℝ)(ht:0≤t)(hb:((1-t) •(1:Matrix B B ℂ)-reducedB q).PosSemidef)
    (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hs:H*cofactorProj q L=H)
    (hp:relativeCofactorPositive q L H):
    (1/4:ℝ)^((r+1)*4)*(t/2)^(r+1)*Real.sqrt (eFrob H)≤
      (52:ℝ)^(2*((r+1)*4))*H.trace.re:=by
  let n:=r+1
  let d:=n*4
  let P:=cofactorProj q L
  let M:=covariance (cofactorSamples L (finiteChartA q))
  let N:=covariance (cofactorSamples L (holeFrameVec q))
  let F:ℝ:=((r+1).factorial:ℝ)
  let b:=F*(2*t)^n
  have Fp:0<F:=by unfold F;exact_mod_cast Nat.factorial_pos _
  have op:0≤b:=by unfold b;positivity
  have nCov:N=F •P:=cofactor_covariance_identity q hq L hL hLL (holeFrameVec q)
    (holeFrameVec_orthogonal q) (holeFrameCovariance q hq)
  have mCov:(M-b •P).PosSemidef:=cofactor_covariance_lower q hq L hL hLL (finiteChartA q)
    (finiteChartA_orthogonal q) (2*t) (by positivity) (chartA_cov_lower q hq t hb)
  have nonM:0≤(H*M).trace.re:=by
    unfold M
    rw [covariance_mean_trace,expect_re]
    exact expect_nonneg' _ (cofactor_product_nonneg q L H hp _ (finiteChartA_product q) (finiteChartA_orthogonal q))
  have trN:(H*N).trace.re=F*H.trace.re:=by
    rw [nCov,Matrix.mul_smul,show H*P=H from hs,Matrix.trace_smul,Complex.smul_re]
    rfl
  have restr:=cofactor_frame_restriction q L H hp
  change (1/4:ℝ)^n*(H*M).trace.re≤(H*N).trace.re at restr
  rw [trN] at restr
  have pm:=covariance_full_moment (cofactorChartA_holo L q) H hh
    (fun x=>cofactor_product_nonneg q L H hp _ (finiteChartA_product q) (finiteChartA_orthogonal q)
      (cofactorChartEquiv (r+1) A B x))
  rw [cofactorChartA_cov] at pm
  have low:=matrix_moment_lower H M P hh hs b op mCov
  have hnorm:0≤eFrob H:=by unfold eFrob;positivity
  have marg:=moment_linear_margin d b (eFrob H) (H*M*H*M).trace.re (H*M).trace.re op hnorm nonM low pm
  have mag:=mul_le_mul_of_nonneg_left marg (pow_nonneg (by norm_num:0≤(1/4:ℝ)) n)
  have mag2:=mul_le_mul_of_nonneg_left restr (pow_nonneg (by norm_num:0≤(52:ℝ)) (2*d))
  have c:(1/4:ℝ)^n*(2*t)^n=(t/2)^n:=by rw [←mul_pow];congr 1;ring
  have endp:F*((1/4:ℝ)^d*(t/2)^n*Real.sqrt (eFrob H))≤F*((52:ℝ)^(2*d)*H.trace.re):=by
    calc
      _=(1/4:ℝ)^n*((1/4:ℝ)^d*b*Real.sqrt (eFrob H)):=by unfold b;rw [←c];ring
      _≤(1/4:ℝ)^n*((52:ℝ)^(2*d)*(H*M).trace.re):=mag
      _=(52:ℝ)^(2*d)*((1/4:ℝ)^n*(H*M).trace.re):=by ring
      _≤(52:ℝ)^(2*d)*(F*H.trace.re):=mag2
      _=_:=by ring
  exact le_of_mul_le_mul_left endp Fp

#print axioms cofactor_frame_restriction
#print axioms entangled_cofactor_margin
end
end SchmidtCollar
