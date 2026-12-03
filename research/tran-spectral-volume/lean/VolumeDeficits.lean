module
public import VolumeOrder
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1500000
variable {J K:Type*}[Fintype J][Fintype K][DecidableEq J][DecidableEq K]

theorem trace_pair_nonneg {X A:Matrix J J ℂ}(hx:X.PosSemidef)(ha:A.PosSemidef):0≤(X*A).trace.re:=by
  obtain ⟨R,hR,hRR⟩:=psd_sqrt_exists A ha
  have he:(X*A).trace=(R*X*R).trace:=by
    rw [←hRR,←Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  rw [he]
  exact traceReal_nonneg (by simpa [hR.isHermitian.eq] using hx.mul_mul_conjTranspose_same R)

theorem trace_real_star(X:Matrix J J ℂ):(Xᴴ).trace.re=X.trace.re:=by
  simp [Matrix.trace_conjTranspose,Complex.star_def]

/-- Squared distance of two isometries after PSD weighting. -/
theorem isometry_deficit(M N:Matrix K J ℂ)(hM:Mᴴ*M=1)(hN:Nᴴ*N=1)
    (A:Matrix J J ℂ)(hA:A.PosSemidef):
    let gamma:=A.trace.re-(Nᴴ*M*A).trace.re
    0≤gamma ∧ ‖(M-N)*A‖≤Real.sqrt (2*gamma)*Real.sqrt (A.trace.re):=by
  dsimp
  obtain ⟨R,hR,hRR⟩:=psd_sqrt_exists A hA
  let X:Matrix K J ℂ:=(M-N)*R
  let g:=A.trace.re-(Nᴴ*M*A).trace.re
  have rHerm:Rᴴ=R:=hR.isHermitian.eq
  have tr:(Xᴴ*X).trace.re=2*g:=by
    have ex:(M-N)ᴴ*(M-N)=2 • (1:Matrix J J ℂ)-Mᴴ*N-Nᴴ*M:=by
      rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hM,hN]
      abel
    have xx:Xᴴ*X=R*(2 • (1:Matrix J J ℂ)-Mᴴ*N-Nᴴ*M)*R:=by
      unfold X
      rw [conjTranspose_mul,rHerm,Matrix.mul_assoc R,←Matrix.mul_assoc (M-N)ᴴ (M-N),ex]
      rw [←Matrix.mul_assoc]
    have cr:((Mᴴ*N)*A).trace.re=((Nᴴ*M)*A).trace.re:=by
      rw [←trace_real_star ((Nᴴ*M)*A),conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,hA.isHermitian.eq,Matrix.trace_mul_comm A]
    rw [xx,Matrix.trace_mul_cycle,hRR]
    rw [Matrix.trace_mul_comm A]
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
      Complex.sub_re, two_nsmul,Matrix.add_mul,Matrix.trace_add,Matrix.one_mul,Complex.add_re,cr,g]
    ring
  have g0:0≤g:=by linarith [traceReal_nonneg (Matrix.posSemidef_conjTranspose_mul_self X)]
  refine ⟨g0,?_⟩
  have bx:‖X‖≤Real.sqrt (2*g):=by simpa [tr] using norm_gram_le X
  have br:‖R‖≤Real.sqrt A.trace.re:=by simpa [rHerm,hRR] using norm_gram_le R
  calc
    ‖(M-N)*A‖=‖X*R‖:=by simp [X,Matrix.mul_assoc,hRR]
    _≤‖X‖*‖R‖:=Matrix.l2_opNorm_mul X R
    _≤_:=mul_le_mul bx br (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Local polar deficit controls the missing support of a contraction. -/
theorem contraction_deficit(S:Matrix J J ℂ)(U:unitary (Matrix J J ℂ))
    (A:Matrix J J ℂ)(hA:A.PosSemidef)(hS:Sᴴ*S≤1):
    let D:=Sᴴ*S
    let g:=A.trace.re-(Sᴴ*(U:Matrix J J ℂ)*A).trace.re
    0≤g ∧ 0≤((1-D)*A).trace.re ∧ ((1-D)*A).trace.re≤2*g:=by
  dsimp
  let u:Matrix J J ℂ:=U
  let D:=Sᴴ*S
  let g:=A.trace.re-(Sᴴ*u*A).trace.re
  have uu:uᴴ*u=1:=U.property.1
  obtain ⟨R,hR,hRR⟩:=psd_sqrt_exists A hA
  have rHerm:Rᴴ=R:=hR.isHermitian.eq
  let X:Matrix J J ℂ:=(S-u)*R
  have tr:(Xᴴ*X).trace.re=2*g-((1-D)*A).trace.re:=by
    have ex:(S-u)ᴴ*(S-u)=D+1-Sᴴ*u-uᴴ*S:=by
      rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,uu]
      dsimp [D];abel
    have xx:Xᴴ*X=R*(D+1-Sᴴ*u-uᴴ*S)*R:=by
      unfold X
      rw [conjTranspose_mul,rHerm,Matrix.mul_assoc R,←Matrix.mul_assoc (S-u)ᴴ (S-u),ex]
      rw [←Matrix.mul_assoc]
    have cr:((uᴴ*S)*A).trace.re=((Sᴴ*u)*A).trace.re:=by
      rw [←trace_real_star ((Sᴴ*u)*A),conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,hA.isHermitian.eq,Matrix.trace_mul_comm A]
    rw [xx,Matrix.trace_mul_cycle,hRR,Matrix.trace_mul_comm A]
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_add,
      Complex.sub_re,Complex.add_re,cr,g]
    ring
  have D1:0≤1-D:=sub_nonneg.mpr hS
  have e0:0≤((1-D)*A).trace.re:=trace_pair_nonneg D1.posSemidef hA
  have ep:=traceReal_nonneg (Matrix.posSemidef_conjTranspose_mul_self X)
  rw [tr] at ep
  exact ⟨by linarith,e0,by linarith⟩

/-- A PSD contraction D almost supports A if Tr((1-D) A) is small.
The bound uses only physical matrix positivity and the Euclidean operator norm. -/
theorem repair_order(A D:Matrix J J ℂ)(hA:A.PosSemidef)(hD:D.PosSemidef)(hd:D≤1)
    (b g:ℝ)(hb:0≤b)(hg:0≤g)(hat:A.trace.re≤b)
    (he:((1-D)*A).trace.re≤2*g):
    A≤b • D+algebraMap ℝ (Matrix J J ℂ) (2*Real.sqrt (2*g)*Real.sqrt A.trace.re):=by
  obtain ⟨R,hR,hRR⟩:=psd_sqrt_exists A hA
  have rh:Rᴴ=R:=hR.isHermitian.eq
  have dh:Dᴴ=D:=hD.isHermitian.eq
  let Q:Matrix J J ℂ:=1-D
  have Q0:0≤Q:=sub_nonneg.mpr hd
  have Qh:Qᴴ=Q:=Q0.posSemidef.isHermitian.eq
  have Qle:Q*Q≤Q:=by
    have c:Commute Q D:=by change (1-D)*D=D*(1-D);simp [Matrix.sub_mul,Matrix.mul_sub]
    have pos:0≤Q*D:=c.mul_nonneg Q0 hD.nonneg
    have e:Q-Q*Q=Q*D:=by dsimp [Q];noncomm_ring
    exact sub_nonneg.mp (e.symm ▸ pos)
  have Dsq:D*D≤D:=by
    have c:Commute D Q:=by change D*(1-D)=(1-D)*D;simp [Matrix.sub_mul,Matrix.mul_sub]
    have pos:0≤D*Q:=c.mul_nonneg hD.nonneg Q0
    have e:D-D*D=D*Q:=by dsimp [Q];noncomm_ring
    exact sub_nonneg.mp (e.symm ▸ pos)
  have qGram:(((Q*R)ᴴ*(Q*R)).trace.re)≤2*g:=by
    have aa:R*(Q*Q)*R≤R*Q*R:=by
      simpa [Matrix.star_eq_conjTranspose,rh,Matrix.mul_assoc] using star_left_conjugate_le_conjugate Qle R
    have e:((Q*R)ᴴ*(Q*R))=R*(Q*Q)*R:=by
      simp [conjTranspose_mul,rh,Qh,Matrix.mul_assoc]
    rw [e]
    apply (traceReal_mono aa).trans
    rw [Matrix.trace_mul_cycle,hRR,Matrix.trace_mul_comm A]
    exact he
  have normQR:‖Q*R‖≤Real.sqrt (2*g):=(norm_gram_le _).trans (Real.sqrt_le_sqrt qGram)
  have normR:‖R‖≤Real.sqrt A.trace.re:=by simpa [rh,hRR] using norm_gram_le R
  have normD:‖D‖≤1:=psd_norm_le_of_le_scalar hD zero_le_one (by simpa using hd)
  have rr:‖R*Q‖=‖Q*R‖:=by
    rw [←Matrix.l2_opNorm_conjTranspose (Q*R),conjTranspose_mul,rh,Qh]
  have diff:A-D*A*D=Q*A+D*A*Q:=by dsimp [Q];noncomm_ring
  have err:‖A-D*A*D‖≤2*Real.sqrt (2*g)*Real.sqrt A.trace.re:=by
    rw [diff]
    refine (norm_add_le _ _).trans ?_
    have left:‖Q*A‖≤Real.sqrt (2*g)*Real.sqrt A.trace.re:=by
      conv_lhs => rw [←hRR,←Matrix.mul_assoc]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul normQR normR (norm_nonneg _) (Real.sqrt_nonneg _))
    have right:‖D*A*Q‖≤Real.sqrt (2*g)*Real.sqrt A.trace.re:=by
      conv_lhs => rw [←hRR]
      have eq:D*(R*R)*Q=D*(R*(R*Q)):=by simp [Matrix.mul_assoc]
      rw [eq]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have h1:‖R*(R*Q)‖≤Real.sqrt A.trace.re*Real.sqrt (2*g):=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul normR (rr ▸ normQR) (norm_nonneg _) (Real.sqrt_nonneg _))
      calc
        _≤1*(Real.sqrt A.trace.re*Real.sqrt (2*g)):=
            mul_le_mul normD h1 (norm_nonneg _) zero_le_one
        _=_:=by ring
    linarith
  have hh:(A-D*A*D).IsHermitian:=hA.isHermitian.sub (by
    unfold Matrix.IsHermitian; simp [conjTranspose_mul,dh,hA.isHermitian.eq,Matrix.mul_assoc])
  have orderErr:A-D*A*D≤algebraMap ℝ (Matrix J J ℂ) (2*Real.sqrt (2*g)*Real.sqrt A.trace.re):=
    herm_le_scalar_of_norm hh err
  have Aorder:A≤algebraMap ℝ (Matrix J J ℂ) b:=
    herm_le_scalar_of_norm hA.isHermitian ((psd_norm_le_trace hA).trans hat)
  have dad:D*A*D≤b • (D*D):=by
    have ee:=star_left_conjugate_le_conjugate Aorder D
    simpa [Matrix.star_eq_conjTranspose,dh,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_one] using ee
  have db:D*A*D≤b•D:=dad.trans (smul_le_smul_of_nonneg_left Dsq hb)
  calc
    A=A-D*A*D+D*A*D:=by abel
    _≤algebraMap ℝ (Matrix J J ℂ) (2*Real.sqrt (2*g)*Real.sqrt A.trace.re)+b•D:=add_le_add orderErr db
    _=_:=add_comm _ _

#print axioms isometry_deficit
#print axioms contraction_deficit
#print axioms repair_order
end
end AbsoluteVolume
