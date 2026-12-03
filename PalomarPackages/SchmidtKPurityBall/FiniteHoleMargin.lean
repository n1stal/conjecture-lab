module
public import FiniteHoleChartPoly

@[expose] public section
open Finset Complex Matrix PPTBoundary QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Kronecker
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {K Ω:Type*}[Fintype K][DecidableEq K][Fintype Ω]

theorem psd_pair_trace_nonneg (A B:Matrix K K ℂ)(ha:A.PosSemidef)(hb:B.PosSemidef):
    0≤(A*B).trace.re:=by
  obtain ⟨C,hC⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  change B=Cᴴ*C at hC
  rw [hC,←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem hermitian_square_psd (H:Matrix K K ℂ)(hh:H.IsHermitian):(H*H).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self H
  rwa [hh.eq] at h

/-- If M dominates beta times a projection supporting H, then the
physical covariance second trace dominates beta² times the actual
squared Frobenius norm of H, even for indefinite H. -/
theorem matrix_moment_lower (H M P:Matrix K K ℂ)(hh:H.IsHermitian)
    (hHP:H*P=H)(b:ℝ)(hb:0≤b)(he:(M-b •P).PosSemidef):
    b^2*eFrob H≤(H*M*H*M).trace.re:=by
  let E:=M-b •P
  have hE:E.PosSemidef:=he
  have ep:M=b •P+E:=by unfold E;abel
  have h0:0≤(H*H*E).trace.re:=psd_pair_trace_nonneg (H*H) E
    (hermitian_square_psd H hh) hE
  have hHEH:(H*E*H).PosSemidef:=by
    have h:=hE.conjTranspose_mul_mul_same H
    rwa [hh.eq] at h
  have h1:0≤(H*E*H*E).trace.re:=psd_pair_trace_nonneg (H*E*H) E hHEH hE
  have h2:(H*E*H).trace=(H*H*E).trace:=by rw [Matrix.trace_mul_cycle]
  have hnorm:(H*H).trace.re=eFrob H:=by
    rw [eFrob,←hsNormSq_sum,hh.eq]
  have exp:(H*M*H*M).trace.re=
      b^2*(H*H).trace.re+2*b*(H*H*E).trace.re+(H*E*H*E).trace.re:=by
    rw [ep]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      hHP,Matrix.trace_add,Matrix.trace_smul,Complex.add_re,Complex.smul_re]
    have eq:(H*H*P)=H*H:=by rw [Matrix.mul_assoc,hHP]
    have eq2:(H*E*H*P)=H*E*H:=by rw [Matrix.mul_assoc (H*E),hHP]
    rw [eq,eq2,h2]
    simp only [smul_eq_mul]
    ring
  rw [exp,hnorm]
  nlinarith only [h1,mul_nonneg hb h0]

def holeProj (q:K→ℂ):Matrix K K ℂ:=1-dyad q q

theorem holeProj_hermitian (q:K→ℂ):(holeProj q).IsHermitian:=by
  rw [Matrix.IsHermitian,holeProj,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    (PPTBoundary.dyad_self_hermitian q).eq]

theorem holeProj_idem (q:K→ℂ)(hq:SchmidtTwo.mass q=1):
    holeProj q*holeProj q=holeProj q:=by
  have e:linf q q=1:=by rw [SchmidtTwo.linf_mass,hq,Complex.ofReal_one]
  unfold holeProj
  simp [Matrix.sub_mul,Matrix.mul_sub,QubitCollar.dyad_mul_dyad,e]

theorem holeProj_psd (q:K→ℂ)(hq:SchmidtTwo.mass q=1):(holeProj q).PosSemidef:=by
  have p:=Matrix.posSemidef_conjTranspose_mul_self (holeProj q)
  rwa [(holeProj_hermitian q).eq,holeProj_idem q hq] at p

theorem holeProj_fixed (q z:K→ℂ)(h:linf q z=0):holeProj q*ᵥz=z:=by
  simp [holeProj,Matrix.sub_mulVec,PPTBoundary.dyad_mulVec_eq,h]

theorem covariance_supported_hole (q:K→ℂ)(z:Ω→K→ℂ)(h:∀x,linf q (z x)=0):
    holeProj q*covariance z=covariance z ∧ covariance z*holeProj q=covariance z:=by
  have e:holeProj q*covariance z=covariance z:=by
    rw [covariance_eq_sum,Matrix.mul_smul,Matrix.mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    unfold dyad
    rw [Matrix.mul_vecMulVec,holeProj_fixed q (z x) (h x)]
  have t:=congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,(holeProj_hermitian q).eq,(covariance_psd z).isHermitian.eq] at t
  exact ⟨e,t⟩

variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

theorem reducedA_psd (q:A×B→ℂ):(reducedA q).PosSemidef:=by
  have e:reducedA q=∑b:B,dyad (fun i=>q (i,b)) (fun i=>q (i,b)):=by
    ext i k
    simp [reducedA,Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum univ (fun b _=>Matrix.posSemidef_vecMulVec_self_star _)

theorem reducedB_psd (q:A×B→ℂ):(reducedB q).PosSemidef:=by
  have e:reducedB q=∑a:A,dyad (fun j=>q (a,j)) (fun j=>q (a,j)):=by
    ext j l
    simp [reducedB,Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum univ (fun a _=>Matrix.posSemidef_vecMulVec_self_star _)

def liftedA (q:A×B→ℂ):Matrix (A×B) (A×B) ℂ:=reducedA q⊗ₖ(1:Matrix B B ℂ)
def liftedB (q:A×B→ℂ):Matrix (A×B) (A×B) ℂ:=(1:Matrix A A ℂ)⊗ₖreducedB q

theorem chartA_cov_formula (q:A×B→ℂ)(hq:SchmidtTwo.mass q=1):
    covariance (finiteChartA q)=(2:ℝ) •(holeProj q+liftedA q-liftedB q):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [finiteChartA_cov_entry,hq,Complex.ofReal_one]
  simp only [liftedA,liftedB,holeProj,Matrix.kronecker_apply,Matrix.smul_apply,
    Complex.real_smul,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,dyad_apply]
  by_cases hi:i=k <;> by_cases hj:j=l <;> simp [hi,hj,Prod.ext_iff] <;> ring

theorem chartA_cov_lower (q:A×B→ℂ)(hq:SchmidtTwo.mass q=1)(t:ℝ)
    (hb:((1-t) •(1:Matrix B B ℂ)-reducedB q).PosSemidef):
    (covariance (finiteChartA q)-(2*t) •holeProj q).PosSemidef:=by
  let P:=holeProj q
  let M:=covariance (finiteChartA q)
  let E:=liftedA q+((1-t) •(1:Matrix (A×B) (A×B) ℂ)-liftedB q)
  have ha:(liftedA q).PosSemidef:=(reducedA_psd q).kronecker Matrix.PosSemidef.one
  have hb':((1-t) •(1:Matrix (A×B) (A×B) ℂ)-liftedB q).PosSemidef:=by
    have hk:((1:Matrix A A ℂ)⊗ₖ((1-t) •(1:Matrix B B ℂ)-reducedB q)).PosSemidef:=
      Matrix.PosSemidef.one.kronecker hb
    have eq:((1:Matrix A A ℂ)⊗ₖ((1-t) •(1:Matrix B B ℂ)-reducedB q))=
       (1-t) •(1:Matrix (A×B) (A×B) ℂ)-liftedB q:=by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,Matrix.smul_apply,
        Complex.real_smul,liftedB,Matrix.one_apply]
      by_cases hi:i=k <;> by_cases hj:j=l <;> simp [hi,hj,Prod.ext_iff]
    rwa [eq] at hk
  have ePSD:E.PosSemidef:=ha.add hb'
  have hPEP:((2:ℝ) •(P*E*P)).PosSemidef:=by
    have h:=ePSD.conjTranspose_mul_mul_same P
    rw [(holeProj_hermitian q).eq] at h
    exact h.smul (by norm_num)
  have pid:P*P=P:=holeProj_idem q hq
  have hM:M=(2:ℝ) •(P+liftedA q-liftedB q):=chartA_cov_formula q hq
  have sup:=covariance_supported_hole q (finiteChartA q) (finiteChartA_orthogonal q)
  have hpmp:P*M*P=M:=by rw [show P*M=M from sup.1,show M*P=M from sup.2]
  have hrel:(2:ℝ) •E=M+((2:ℝ)*(1-t)) •(1:Matrix (A×B) (A×B) ℂ)-(2:ℝ) •P:=by
    unfold E
    rw [hM]
    simp only [smul_add,smul_sub,smul_smul]
    abel
  have eq:(2:ℝ) •(P*E*P)=M-(2*t) •P:=by
    calc
      _=P*((2:ℝ) •E)*P:=by rw [Matrix.mul_smul,Matrix.smul_mul]
      _=_:=by
        rw [hrel]
        simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
          Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hpmp,pid]
        have e:((2:ℝ)*(1-t)) •P-(2:ℝ) •P=(-(2*t)) •P:=by
          rw [←sub_smul];congr 1;ring
        rw [add_sub_assoc,e,neg_smul,sub_eq_add_neg]
  rw [eq] at hPEP
  exact hPEP

#print axioms matrix_moment_lower
#print axioms holeProj_psd
#print axioms chartA_cov_lower
end
end SchmidtCollar
