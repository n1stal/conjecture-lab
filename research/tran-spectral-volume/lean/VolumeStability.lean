module
public import VolumeEmbed
public import VolumeDeficits
public import VolumeScalar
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
set_option maxHeartbeats 2200000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- Actual physical witness trace-norm rigidity, uniform in Bob's dimension. -/
theorem blockPositive_norm_stability
    (W:Bipartite A B)(hh:W.IsHermitian)(hb:bp W)(ht:W.trace.re=1)
    (hm:2≤Fintype.card A):
    let m:ℝ:=Fintype.card A
    let n:=traceNormHerm W hh
    n≤m ∧ ‖W‖≤1/m+4*m*Real.sqrt (m-n):=by
  classical
  dsimp
  let m:ℝ:=Fintype.card A
  have hm2:2≤m:=by change (2:ℝ)≤(Fintype.card A:ℝ);exact_mod_cast hm
  have hm0:0≤m:=by linarith
  choose U P hp hP using fun i j:A=>exists_unitary_polar (block W i j)
  obtain ⟨S,sh,spsd,sTr,sNorm⟩:=sign_exists W hh
  let s:Bipartite A B:=S
  let t:A→ℝ:=fun i=>(block W i i).trace.re
  let a:A→A→ℝ:=fun i j=>(P i j).trace.re
  let g:A→A→ℝ:=fun i j=>a i j-(block s j i*block W i j).trace.re
  let d:=m-traceNormHerm W hh
  let D:A→A→Matrix B B ℂ:=fun i j=>(block s i j)ᴴ*block s i j
  have t0(i:A):0≤t i:=traceReal_nonneg (diagonal_block_psd hh hb i)
  have ts:∑i,t i=1:=by
    simp only [t,Matrix.trace,Matrix.diag_apply,Complex.re_sum,block]
    simpa [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum] using ht
  have a0(i j:A):0≤a i j:=traceReal_nonneg (hp i j)
  have abe(i j:A):a i j≤Real.sqrt (t i)*Real.sqrt (t j):=
    polar_block_trace_le hh hb i j (U i j) (P i j) (hp i j) (hP i j)
  have aSumBound:(∑i:A,∑j:A,a i j)≤(∑i,Real.sqrt (t i))^2:=by
    refine (sum_le_sum (fun i _=>sum_le_sum (fun j _=>abe i j))).trans_eq ?_
    simp only [←Finset.mul_sum,←Finset.sum_mul,pow_two]
  have sqSumBound:(∑i,Real.sqrt (t i))^2≤m:=by
    have e:=sum_mul_sq_le_sq_mul_sq (s:=univ) (fun i=>Real.sqrt (t i)) (fun _=> (1:ℝ))
    simpa [Real.sq_sqrt (t0 _),ts,m] using e
  have Dpsd(i j:A):(D i j).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self _
  have Dsum(j:A):∑i,D i j=1:=col_gram_sum S j
  have Dle(i j:A):D i j≤1:=by
    rw [←Dsum j]
    exact single_le_sum (fun k _=>(Dpsd k j).nonneg) (mem_univ i)
  have Bstar(i j:A):(block s i j)ᴴ=block s j i:=by rw [block_star,show sᴴ=s from sh.eq]
  have loc(i j:A):0≤g i j ∧ 0≤((1-D i j)*P i j).trace.re ∧
      ((1-D i j)*P i j).trace.re≤2*g i j:=by
    have h:=contraction_deficit (block s i j) (U i j) (P i j) (hp i j) (Dle i j)
    dsimp at h
    rw [Bstar,Matrix.mul_assoc,←hP i j] at h
    simpa only [g,a,D,Bstar] using h
  have g0(i j:A):0≤g i j:=(loc i j).1
  have gs:(∑i:A,∑j:A,g i j)=(∑i:A,∑j:A,a i j)-traceNormHerm W hh:=by
    simp only [g,Finset.sum_sub_distrib]
    have st:(∑i:A,∑j:A,(block s j i*block W i j).trace.re)=traceNormHerm W hh:=by
      simp_rw [←Complex.re_sum]
      rw [←trace_block_product]
      exact sTr
    rw [st]
  have d0:0≤d:=by
    have gg:0≤∑i:A,∑j:A,g i j:=sum_nonneg fun i _=>sum_nonneg fun j _=>g0 i j
    rw [gs] at gg
    dsimp [d]
    linarith [aSumBound.trans sqSumBound]
  have ng:traceNormHerm W hh≤(∑i,Real.sqrt (t i))^2:=by
    have gg:0≤∑i:A,∑j:A,g i j:=sum_nonneg fun i _=>sum_nonneg fun j _=>g0 i j
    rw [gs] at gg
    linarith
  have gsle:(∑i:A,∑j:A,g i j)≤d:=by rw [gs];dsimp [d];linarith [aSumBound.trans sqSumBound]
  let b:=1/m+2*Real.sqrt d
  have b0:0≤b:=by dsimp [b]; positivity
  have tBound(i:A):t i≤b:=by
    apply trace_alloc_bound t t0 ts d d0 hm _ i
    change m-d≤(∑i,Real.sqrt (t i))^2
    dsimp [d];linarith
  have aBound(i j:A):a i j≤b:=by
    apply (abe i j).trans
    refine (mul_le_mul (Real.sqrt_le_sqrt (tBound i)) (Real.sqrt_le_sqrt (tBound j))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [←pow_two,Real.sq_sqrt b0]
  let er:A→A→ℝ:=fun i j=>Real.sqrt (2*g i j)*Real.sqrt (a i j)
  let E:=∑i:A,∑j:A,er i j
  have er0(i j:A):0≤er i j:=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have E0:0≤E:=sum_nonneg fun i _=>sum_nonneg fun j _=>er0 i j
  have Ebound:E≤Real.sqrt (2*d)*Real.sqrt m:=by
    have cs:=Real.sum_sqrt_mul_sqrt_le (s:=univ) (f:=fun p:A×A=>2*g p.1 p.2)
      (g:=fun p:A×A=>a p.1 p.2) (fun p=>mul_nonneg (by norm_num) (g0 _ _)) (fun p=>a0 _ _)
    simp only [Fintype.sum_prod_type] at cs
    simp_rw [←Finset.mul_sum] at cs
    change E≤Real.sqrt (2*∑i:A,∑j:A,g i j)*Real.sqrt (∑i:A,∑j:A,a i j) at cs
    exact cs.trans (mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left gsle (by norm_num)))
      (Real.sqrt_le_sqrt (aSumBound.trans sqSumBound)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have colErr(j:A):∑i,er i j≤E:=by
    dsimp [E]
    apply sum_le_sum
    intro i _
    exact single_le_sum (fun k _=>er0 i k) (mem_univ j)
  have orderP(i j:A):P i j≤b • D i j+algebraMap ℝ (Matrix B B ℂ) (2*er i j):=by
    simpa [er,←mul_assoc] using repair_order (P i j) (D i j) (hp i j) (Dpsd i j)
      (Dle i j) b (g i j) b0 (g0 i j) (aBound i j) (loc i j).2.2
  let C:A→Matrix B B ℂ:=fun j=>∑i,P i j
  have Cpsd(j:A):(C j).PosSemidef:=Matrix.posSemidef_sum univ (fun i _=>hp i j)
  have Cbound(j:A):C j≤algebraMap ℝ (Matrix B B ℂ) (b+2*E):=by
    have lhs:=sum_le_sum (s:=univ) fun i _=>orderP i j
    rw [sum_add_distrib,←Finset.smul_sum,Dsum j,←map_sum,←Finset.mul_sum] at lhs
    have lhs':C j≤algebraMap ℝ (Matrix B B ℂ) (b+2*∑i,er i j):=by
      simpa [C,Algebra.algebraMap_eq_smul_one,smul_add,←add_smul] using lhs
    exact lhs'.trans (scalar_order_mono (by linarith [colErr j]))
  let G:Bipartite A B:=∑j:A,emb j*C j*(emb j)ᴴ
  have Gpsd:G.PosSemidef:=Matrix.posSemidef_sum univ (fun j _=>(Cpsd j).mul_mul_conjTranspose_same _)
  have bE0:0≤b+2*E:=by positivity
  have Gnorm:‖G‖≤b+2*E:=
    psd_norm_le_of_le_scalar Gpsd bE0 (diagonal_assembly_le C (b+2*E) Cbound)
  let F:A→A→Bipartite A B:=fun i j=>(s*emb (B:=B) i*(U i j:Matrix B B ℂ)-emb (B:=B) j)*P i j*(emb j)ᴴ
  have Ferr(i j:A):‖F i j‖≤er i j:=by
    let M:Matrix (A×B) B ℂ:=s*emb (B:=B) i*(U i j:Matrix B B ℂ)
    let N:Matrix (A×B) B ℂ:=emb j
    have su:sᴴ*s=1:=S.property.1
    have uu:(U i j:Matrix B B ℂ)ᴴ*(U i j:Matrix B B ℂ)=1:=(U i j).property.1
    have mu:Mᴴ*M=1:=by
      unfold M
      simp only [conjTranspose_mul,Matrix.mul_assoc]
      rw [←Matrix.mul_assoc sᴴ s,su,Matrix.one_mul,
        ←Matrix.mul_assoc (emb i)ᴴ (emb i),emb_self,Matrix.one_mul,uu]
    have nu:Nᴴ*N=1:=emb_self j
    have score:(Nᴴ*M)*P i j=block s j i*block W i j:=by
      unfold M N
      rw [hP i j,←block_emb]
      simp [Matrix.mul_assoc]
    have hz:‖(M-N)*P i j‖≤er i j:=by
      have zz:=(isometry_deficit M N mu nu (P i j) (hp i j)).2
      simpa [score,er,g,a] using zz
    change ‖((M-N)*P i j)*Nᴴ‖≤_
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc
      _≤er i j*1:=mul_le_mul hz (emb_star_norm j) (norm_nonneg _) (er0 i j)
      _=_:=mul_one _
  have fsum:s*W-G=∑i:A,∑j:A,F i j:=by
    unfold F
    simp only [Matrix.sub_mul,sum_sub_distrib]
    have pos:(∑i:A,∑j:A,s*emb (B:=B) i*(U i j:Matrix B B ℂ)*P i j*(emb j)ᴴ)=s*W:=by
      conv_rhs => rw [block_reconstruct W]
      simp only [Matrix.mul_sum,Matrix.mul_assoc]
      congr 1;funext i;congr 1;funext j
      rw [←Matrix.mul_assoc (U i j:Matrix B B ℂ),←hP i j]
    have neg:(∑i:A,∑j:A,emb j*P i j*(emb j)ᴴ)=G:=by
      rw [sum_comm]
      dsimp [G,C]
      simp only [Matrix.mul_sum,Matrix.sum_mul]
    rw [pos,neg]
  have fNorm:‖s*W-G‖≤E:=by
    rw [fsum]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro i _
    exact (norm_sum_le _ _).trans (sum_le_sum fun j _=>Ferr i j)
  have wNorm:‖W‖≤b+3*E:=by
    rw [←sNorm]
    have e:s*W=s*W-G+G:=by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨by dsimp [d,m] at d0;linarith,wNorm.trans ?_⟩
  change b+3*E≤1/m+4*m*Real.sqrt d
  have em:Real.sqrt (2*d)*Real.sqrt m≤m*Real.sqrt d:=by
    rw [←Real.sqrt_mul (by positivity:0≤(2:ℝ)*d)]
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow,Real.sq_sqrt d0]
      nlinarith [mul_nonneg (show 0≤m^2-2*m by nlinarith) d0]
  dsimp [b]
  nlinarith [Ebound.trans em,Real.sqrt_nonneg d,mul_nonneg (by linarith:0≤m-2) (Real.sqrt_nonneg d)]

#print axioms blockPositive_norm_stability
end
end AbsoluteVolume
