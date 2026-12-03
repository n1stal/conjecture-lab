module
public import ClarisseSchmidtLift

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2000000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

theorem pure_positive_beta [Nonempty A][Nonempty B](z:A×B→ℂ)(hz:mass z=1)
    (beta:ℝ)(hb0:0≤beta)(hb14:beta≤14):
    schmidtK 2 ((1:Mat A B)+beta •dyad z z):=by
  have h1:=SNk_smul (pure_fourteen z hz) (beta/14) (by positivity)
  have h2:=SNk_smul (SN2_one (A:=A) (B:=B)) (1-beta/14) (by linarith)
  have h:=SN2_add h1 h2
  have e:(beta/14) •((1:Mat A B)+(14:ℝ) •dyad z z)+(1-beta/14) •(1:Mat A B)=
      (1:Mat A B)+beta •dyad z z:=by
    ext i j
    simp [Complex.real_smul]
    push_cast
    ring
  rwa [e] at h

theorem density_eFrob_le_one (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1):
    eFrob rho≤1:=by
  let U0:=hr.isHermitian.eigenvectorUnitary
  let U:Mat A B:=U0
  let l:=hr.isHermitian.eigenvalues
  have u1:Uᴴ*U=1:=U0.property.1
  have l0(i:A×B):0≤l i:=hr.eigenvalues_nonneg i
  have ls:(∑i,l i)=1:=by
    have e:=congrArg Complex.re hr.isHermitian.trace_eq_sum_eigenvalues
    simpa [ht,l,Complex.re_sum,Function.comp_def] using e.symm
  have l1(i:A×B):l i≤1:=(single_le_sum (fun j _=>l0 j) (mem_univ i)).trans_eq ls
  have hs:(∑i,l i^2)≤1:=by
    calc
      _≤∑i,l i:=sum_le_sum fun i _=>by nlinarith [mul_nonneg (l0 i) (sub_nonneg.mpr (l1 i))]
      _=1:=ls
  have spec:rho=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U0,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hr.isHermitian.spectral_theorem
  have qspec:rho*rho=U*diagonal (fun i=>(l i:ℂ)^2)*Uᴴ:=by
    rw [spec]
    calc
      _=U*(diagonal (fun i=>(l i:ℂ))*(Uᴴ*U)*diagonal (fun i=>(l i:ℂ)))*Uᴴ:=by simp [Matrix.mul_assoc]
      _=_:=by rw [u1,Matrix.mul_one,diagonal_mul_diagonal];simp [pow_two]
  have ep:purity rho=∑i,l i^2:=by
    unfold purity
    rw [qspec,trace_mul_cycle,u1,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    apply sum_congr rfl;intro i _
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rwa [←ep,purity_eq_eFrob hr.isHermitian] at hs

theorem eFrob_real_smul (beta:ℝ)(X:Mat A B):
    eFrob (beta •X)=beta^2*eFrob X:=by
  unfold eFrob
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  change ‖(beta:ℂ)*X i j‖^2=beta^2*‖X i j‖^2
  rw [norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]

/-- Exact k=2 instance of Clarisse's 2005/2006 Conjecture II.1:
every finite bipartite complex density matrix, arbitrary mixed state,
for the entire interval [-1,14]. -/
theorem clarisse_schmidt_two_white_noise (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (beta:ℝ)(hlo:-1≤beta)(hhi:beta≤14):
    schmidtK 2 ((1:Mat A B)+beta •rho):=by
  classical
  by_cases hb:0≤beta
  · have hN:Nonempty (A×B):=by
      by_contra h
      letI:IsEmpty (A×B):=not_nonempty_iff.mp h
      simp [Matrix.trace] at ht
    let p:A×B:=Classical.choice hN
    letI:Nonempty A:=⟨p.1⟩
    letI:Nonempty B:=⟨p.2⟩
    obtain ⟨l,v,hl,hv,he⟩:=PSD_unit_spectral rho hr
    have ls:(∑i,l i)=1:=by
      rw [he,Matrix.trace_sum] at ht
      simp only [Matrix.trace_smul,trace_dyad,linf_mass,hv,Complex.ofReal_one,smul_eq_mul,
        Complex.real_smul,mul_one] at ht
      rw [←Complex.ofReal_sum] at ht
      exact_mod_cast ht
    let F(i:A×B):Mat A B:=(1:Mat A B)+beta •dyad (v i) (v i)
    have hh:schmidtK 2 (∑i,l i •F i):=
      SN2_sum _ (fun i=>SNk_smul (pure_positive_beta (v i) (hv i) beta hb hhi) _ (hl i))
    have e:(∑i,l i •F i)=(1:Mat A B)+beta •rho:=by
      unfold F
      simp_rw [smul_add,sum_add_distrib,smul_smul]
      rw [←sum_smul,ls,one_smul]
      simp_rw [mul_comm (l _) beta,←smul_smul]
      rw [←smul_sum,←he]
    rwa [e] at hh
  have hβsq:beta^2≤1:=by
    have h0:beta≤0:=le_of_not_ge hb
    nlinarith [mul_nonneg (show 0≤1+beta by linarith) (show 0≤1-beta by linarith)]
  have hF:eFrob ((1:Mat A B)+beta •rho-1)≤1:=by
    have e:((1:Mat A B)+beta •rho-1)=beta •rho:=by abel
    rw [e,eFrob_real_smul]
    have hρ:=density_eFrob_le_one rho hr ht
    have hρ0:0≤eFrob rho:=by unfold eFrob;positivity
    calc
      _≤1*eFrob rho:=mul_le_mul_of_nonneg_right hβsq hρ0
      _≤1:=by linarith
  have hherm:(beta •rho).IsHermitian:=by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul,hr.isHermitian.eq]
    rfl
  exact separable_SNk (by decide) (arbitrary_unit_ball (Matrix.isHermitian_one.add hherm) hF)

/-- Mathematical one-copy distillability: the partial transpose is negative
on one Schmidt-rank-at-most-two vector. This strict criterion makes no
claim for equality or for multiple copies. -/
theorem one_copy_distillability_strict (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (u:A×B→ℂ)(hu:mass u=1)(lambda:ℝ)(hl:lambda< -(1/14:ℝ))
    (he:HildebrandPhysical.pt rho*ᵥu=(lambda:ℂ) •u):
    ∃z:A×B→ℂ,rankK 2 z∧(ses (HildebrandPhysical.pt rho) z z).re<0:=by
  let H:=HildebrandPhysical.pt rho
  have trH:H.trace=1:=by unfold H;rw [pt_trace,ht]
  have hSN:=pure_fourteen u hu
  have huTrace:(H*dyad u u).trace=(lambda:ℂ):=by
    rw [trace_mul_d,ses]
    change star u ⬝ᵥ (H*ᵥu)=(lambda:ℂ)
    rw [show H*ᵥu=(lambda:ℂ) •u from he,dotProduct_smul]
    change (lambda:ℂ)*linf u u=(lambda:ℂ)
    rw [linf_mass,hu,Complex.ofReal_one,mul_one]
  have bad:(H*((1:Mat A B)+(14:ℝ) •dyad u u)).trace.re<0:=by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,trH,huTrace]
    simp [Complex.real_smul,Complex.add_re,Complex.mul_re]
    linarith
  obtain ⟨N,w,z,hw,hz,hsum⟩:=hSN
  by_contra hnone
  have hn(i:Fin N):0≤(ses H (z i) (z i)).re:=le_of_not_gt (fun h=>hnone ⟨z i,hz i,h⟩)
  rw [hsum,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum] at bad
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,trace_mul_d] at bad
  exact (not_lt_of_ge (sum_nonneg fun i _=>mul_nonneg (hw i) (hn i))) bad

#print axioms clarisse_schmidt_two_white_noise
#print axioms one_copy_distillability_strict
end
end ClarisseK2

