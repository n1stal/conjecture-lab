module
public import CommonFactorFamily
public import NearProductProjection -- finite-dimensional physical contraction; no new analytic hypothesis

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {A B I:Type*}[Fintype A][Fintype B][Fintype I]
  [DecidableEq A][DecidableEq B][DecidableEq I]

def CommonColumns(P:Matrix (A×B) I ℂ):Prop:=
  (∃a:A→ℂ,∃b:I→B→ℂ,P=columnsOf (fun i=>prodVec a (b i)))∨
  (∃a:I→A→ℂ,∃b:B→ℂ,P=columnsOf (fun i=>prodVec (a i) b))

theorem commonColumns_product(P:Matrix (A×B) I ℂ)(h:CommonColumns P)(u:I→ℂ):
    ∃a:A→ℂ,∃b:B→ℂ,P*ᵥu=prodVec a b:=by
  rcases h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩
  · refine ⟨a,∑i,u i •b i,?_⟩
    funext p
    simp only [columnsOf,Matrix.mulVec,dotProduct,prodVec,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · refine ⟨∑i,u i •a i,b,?_⟩
    funext p
    simp only [columnsOf,Matrix.mulVec,dotProduct,prodVec,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    ring

theorem rankK_sub_product {k:ℕ}{z:A×B→ℂ}(h:rankK k z)(a:A→ℂ)(b:B→ℂ):
    rankK (k+1) (z-prodVec a b):=by
  obtain ⟨u,v,hz⟩:=h
  refine ⟨Fin.cons (-a) u,Fin.cons b v,?_⟩
  rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero]
  simp only [Fin.cons_succ]
  have e:prodVec (-a) b= -prodVec a b:=by ext p;simp [prodVec]
  rw [e,←hz]
  abel

theorem oblique_rank_increase(Q P:Matrix (A×B) I ℂ)(hp:CommonColumns P)
    {k:ℕ}{z:A×B→ℂ}(hz:rankK k z):rankK (k+1) (oblique Q P*ᵥz):=by
  let u:=(Qᴴ*P)⁻¹*ᵥ(Qᴴ*ᵥz)
  obtain ⟨a,b,he⟩:=commonColumns_product P hp u
  have e:oblique Q P*ᵥz=z-P*ᵥu:=by
    unfold oblique u
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rw [e,he]
  exact rankK_sub_product hz a b

theorem oblique_supported(Q P:Matrix (A×B) I ℂ)(hu:IsUnit (Qᴴ*P))(z:A×B→ℂ):
    orthoCompProj Q*ᵥ(oblique Q P*ᵥz)=oblique Q P*ᵥz:=by
  have hz:Qᴴ*ᵥ(oblique Q P*ᵥz)=0:=by
    rw [Matrix.mulVec_mulVec,oblique_left_zero Q P hu,Matrix.zero_mulVec]
  unfold orthoCompProj
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,sub_zero]

def relativeKPositive(k:ℕ)(S H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀z:A×B→ℂ,S*ᵥz=z → rankK k z → 0≤(ses H z z).re

/-- Common-factor holes have a uniform physical relative margin. The test
family is simply T applied to the isotropic product polynomial, so its
actual Schmidt rank is at most two. -/
theorem common_factor_relative_margin {k:ℕ}(hk:2≤k)
    (Q P:Matrix (A×B) I ℂ)(hq:Qᴴ*Q=1)(hp:CommonColumns P)
    (hd:‖P-Q‖≤(1/1000000:ℝ))(H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)
    (hS:H*orthoCompProj Q=H)(hPos:relativeKPositive k (orthoCompProj Q) H):
    ((1/4:ℝ)^2/(2*(52:ℝ)^4))*‖H‖≤H.trace.re:=by
  let T:=oblique Q P
  let S:=orthoCompProj Q
  let E:=T*Tᴴ-S
  let M:=T*Tᴴ
  have hu:=oblique_isUnit Q P hq hd (by norm_num)
  obtain ⟨hE,eE⟩:=oblique_covariance_error Q P hq hd (by norm_num)
  change E.PosSemidef at hE
  have hbound:‖E‖≤(1/4:ℝ)^2/(2*(52:ℝ)^4):=eE.trans (by norm_num)
  let Z (x:FullProductVar A B→NoiseΩ):A×B→ℂ:=T*ᵥfullProductOn x
  have hZ:HoloPoly 2 Z:=HoloPoly_linear (fullProduct_holo (A:=A) (B:=B)) (Matrix.mulVecBilin ℂ ℂ T)
  have hCov:covariance Z=M:=by
    unfold Z M
    rw [covariance_linear_push,fullProductOn_covariance,Matrix.mul_one]
  have hpZ:∀x,0≤(ses H (Z x) (Z x)).re:=by
    intro x
    apply hPos _ (oblique_supported Q P hu _)
    apply rankK_mono hk
    exact oblique_rank_increase Q P hp (rankK_prod 1 le_rfl _ _)
  have hpm:=covariance_full_moment hZ H hh hpZ
  rw [hCov] at hpm
  have htrace:0≤(H*M).trace.re:=by
    rw [←hCov,covariance_mean_trace,expect_re]
    exact expect_nonneg' _ hpZ
  have hdom:(M-(1:ℝ) •S).PosSemidef:=by
    rw [one_smul]
    exact hE
  have low:=matrix_moment_lower H M S hh hS 1 zero_le_one hdom
  have hF:0≤eFrob H:=by unfold eFrob;positivity
  have marg:=moment_linear_margin 2 1 (eFrob H) (H*M*H*M).trace.re (H*M).trace.re
    zero_le_one hF htrace low hpm
  have hnorm:Real.sqrt (eFrob H)=‖H‖:=by
    rw [←frob_sq_eFrob,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [hnorm,mul_one] at marg
  have trE:(H*M).trace.re=H.trace.re+(H*E).trace.re:=by
    unfold E
    have e:H*(T*Tᴴ-S)=H*M-H:=by
      rw [Matrix.mul_sub,hS]
    rw [e,Matrix.trace_sub,Complex.sub_re]
    ring
  rw [trE] at marg
  have pair: (H*E).trace.re≤‖H‖*((1/4:ℝ)^2/(2*(52:ℝ)^4)):=
    (le_abs_self _).trans ((frob_pairing_bound H E hh).trans
      (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)))
  norm_num at marg pair ⊢
  linarith
end
end SchmidtCollar
#print axioms SchmidtCollar.common_factor_relative_margin
