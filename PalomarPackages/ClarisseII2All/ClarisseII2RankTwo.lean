module
public import ClarisseII2AllK

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {J:Type*}[Fintype J][DecidableEq J]

/-- Every saturated rank-k coefficient vector also obeys the
principal-minor inequality of its positive projection, for arbitrary
local dimension. -/
theorem saturated_pair_nonneg(k:ℕ)(hk:0<k){z:Vec J}(hr:rankK k z)
    (heq:normSq (vecTrace z)=(k:ℝ)*mass z)(i j:J):
    0≤pairGap z i j:=by
  by_cases hz:z=0
  · simp [hz,pairGap]
  obtain ⟨c,P,hh,hid,ht,hzP⟩:=saturated_projection k hk hr hz heq
  have hi:Pᴴ*P=P:=by rw [hh,hid]
  let v(i:J):J→ℂ:=fun h=>P h i
  have gram(i j:J):(∑h:J,conj (v i h)*v j h)=P i j:=by
    have e:=congrArg (fun M:SqMat J=>M i j) hi
    simpa [v,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] using e
  have pd(i:J):P i i=(mass (v i):ℂ):=by
    have e:linf (v i) (v i)=P i i:=gram i i
    rw [linf_mass] at e
    exact e.symm
  have hminor:normSq (P i j)≤mass (v i)*mass (v j):=by
    have h:=diagonal_Cauchy (fun l=>conj (v i l)) (v j)
    rw [gram] at h
    have e:mass (fun l=>conj (v i l))=mass (v i):=by simp [mass,Complex.normSq_conj]
    rwa [e] at h
  unfold pairGap
  rw [hzP (i,i),hzP (j,j),hzP (i,j),pd i,pd j,map_mul,Complex.conj_ofReal,Complex.normSq_mul]
  have e:c*(mass (v i):ℂ)*(conj c*(mass (v j):ℂ))=
      (c*conj c)*((mass (v i)*mass (v j):ℝ):ℂ):=by push_cast;ring
  rw [e,Complex.mul_conj]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hminor (normSq_nonneg c))

theorem face_pair_nonneg(k:ℕ)(hk:0<k)(a:J→ℝ)(ha:∀i,0≤a i)
    {X:State J}(hx:schmidtK k X)(hg:traceGap k a X=0)(i j:J):
    0≤weightedPair a i j X:=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨N,w,z,hw,hz,he⟩:=hx
  rw [he,map_sum] at hg
  simp only [map_smul,smul_eq_mul] at hg
  have hnon(s:Fin N):0≤w s*traceGap k a (dyad (z s) (z s)):=
    mul_nonneg (hw s) (gap_ray_nonneg k hk a ha (hz s))
  have hzero(s:Fin N):w s*traceGap k a (dyad (z s) (z s))=0:=
    (sum_eq_zero_iff_of_nonneg (fun s _=>hnon s)).mp hg s (mem_univ s)
  rw [he,map_sum]
  apply sum_nonneg
  intro s _
  simp only [map_smul,smul_eq_mul]
  rcases mul_eq_zero.mp (hzero s) with e|e
  · simp [e]
  · rw [traceGap_ray k a ha] at e
    have e2:normSq (vecTrace (filterVec a (z s)))=(k:ℝ)*mass (filterVec a (z s)):=by
      rw [mul_comm]
      apply (div_eq_iff hkR.ne').1
      linarith
    rw [weightedPair_ray a ha]
    exact mul_nonneg (hw s) (saturated_pair_nonneg k hk (filter_rank k a (hz s)) e2 i j)

-- These definitions are proof-local auxiliaries. The selected endpoints
-- use the exact inline coefficient function so no new shared statement
-- definitions are needed for independent structural comparison.
def twoPairAmps(x y:ℝ):Fin 4→ℝ:=fun i=>if i.val<2 then x else y

theorem k2_square_identity(x y:ℝ)(a:Fin 4→ℝ):
    (2*x*y/7)*denominator 2 a-numerator 2 (twoPairAmps x y) a=
      6*(2*x*y/7)*((a 0+a 1)/2-(a 2+a 3)/2)^2+
      (2*x^2-2*x*y/7)*((a 0-a 1)^2/2)+
      (2*y^2-2*x*y/7)*((a 2-a 3)^2/2):=by
  norm_num [numerator,denominator,twoPairAmps,Fin.sum_univ_four]
  ring

/-- Whole continuum of counterexamples to the conjectured witness
optimality at k=2 and local dimension four, including its exact
proposed witness maximum. -/
theorem two_pair_rank_two_counterexample(x y:ℝ)(hx:0<x)(hy:0<y)
    (hlo:7*y<2*x)(hhi:x<7*y)(hn:2*(x^2+y^2)=1):
    let b:Fin 4→ℝ:=fun i=>if i.val<2 then x else y
    conjecturedBound 2 b=2*x*y/7 ∧ 2*x*y/7<randomRobust 2 b:=by
  let b:=twoPairAmps x y
  change conjecturedBound 2 b=2*x*y/7 ∧ 2*x*y/7<randomRobust 2 b
  let lam:ℝ:=2*x*y/7
  have lp:0<lam:=by dsimp [lam];positivity
  have xy:y<x:=by linarith
  have Ly:lam<2*y^2:=by
    dsimp [lam]
    nlinarith only [mul_pos hy (sub_pos.mpr hhi)]
  have Lx:lam<2*x^2:=by
    have e:y^2≤x^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr xy.le) (add_nonneg hx.le hy.le)]
    linarith
  have Llow:y^2<lam:=by
    dsimp [lam]
    nlinarith only [mul_pos hy (sub_pos.mpr hlo)]
  have hg(a:Fin 4→ℝ):numerator 2 b a≤lam*denominator 2 a:=by
    have h:=k2_square_identity x y a
    change lam*denominator 2 a-numerator 2 b a=
        6*lam*((a 0+a 1)/2-(a 2+a 3)/2)^2+
        (2*x^2-lam)*((a 0-a 1)^2/2)+
        (2*y^2-lam)*((a 2-a 3)^2/2) at h
    have e1:0≤6*lam*((a 0+a 1)/2-(a 2+a 3)/2)^2:=by positivity
    have e2:0≤(2*x^2-lam)*((a 0-a 1)^2/2):=
      mul_nonneg (sub_nonneg.mpr Lx.le) (by positivity)
    have e3:0≤(2*y^2-lam)*((a 2-a 3)^2/2):=
      mul_nonneg (sub_nonneg.mpr Ly.le) (by positivity)
    linarith
  let a:Fin 4→ℝ:=fun _=>1
  have a0:∀i,0≤a i:=fun _=>by norm_num [a]
  have an:a≠0:=by
    intro h
    have e:=congrFun h 0
    norm_num [a] at e
  have he:numerator 2 b a=lam*denominator 2 a:=by
    have h:=k2_square_identity x y a
    change lam*denominator 2 a-numerator 2 b a=_ at h
    norm_num [a] at h
    linarith
  have lb:conjecturedBound 2 b=lam:=
    selected_max_exact 2 (by decide) b a lam a0 an he (fun z _=>hg z)
  have bnorm:(∑i:Fin 4,(b i)^2)=1:=by
    norm_num [b,twoPairAmps,Fin.sum_univ_four]
    linarith [hn]
  have hne:¬schmidtK 2 (noise b lam):=by
    intro hs
    have gap:traceGap 2 a (noise b lam)=0:=by rw [gap_noise 2 (by decide),he,sub_self,zero_div]
    have p:=face_pair_nonneg 2 (by decide) a a0 hs gap 2 3
    rw [pair_noise a b lam 2 3 (by decide)] at p
    norm_num [a,b,twoPairAmps] at p
    nlinarith
  exact ⟨lb,robustness_strict 2 (by decide) b bnorm lam hne⟩

/-- Explicit exact physical k=2 counterexample, completing all k≥2.
The conjectured optimum is 4/119, actual robustness strictly greater. -/
theorem clarisse_II2_rank_two_counterexample:
    let b:Fin 4→ℝ:=fun i=>if i.val<2 then 4/Real.sqrt 34 else 1/Real.sqrt 34
    (∀i,0<b i)∧(∑i,b i^2)=1∧
    (rho b).PosSemidef∧(rho b).trace=1∧
    conjecturedBound 2 b=4/119∧4/119<randomRobust 2 b:=by
  let r:=Real.sqrt (34:ℝ)
  have rp:0<r:=Real.sqrt_pos.2 (by norm_num)
  have rs:r^2=34:=Real.sq_sqrt (by norm_num)
  let x:ℝ:=4/r
  let y:ℝ:=1/r
  have xp:0<x:=div_pos (by norm_num) rp
  have yp:0<y:=one_div_pos.mpr rp
  have xy:x=4*y:=by simp [x,y,div_eq_mul_inv]
  have xs:x^2=16/34:=by unfold x;rw [div_pow,rs];norm_num
  have ys:y^2=1/34:=by unfold y;rw [div_pow,rs];norm_num
  have hn:2*(x^2+y^2)=1:=by rw [xs,ys];norm_num
  have lo:7*y<2*x:=by rw [xy];linarith
  have hi:x<7*y:=by rw [xy];linarith
  have e:=two_pair_rank_two_counterexample x y xp yp lo hi hn
  let b:=twoPairAmps x y
  have bn:(∑i:Fin 4,(b i)^2)=1:=by norm_num [b,twoPairAmps,Fin.sum_univ_four];linarith [hn]
  have bp(i:Fin 4):0<b i:=by
    unfold b twoPairAmps
    split_ifs
    · exact xp
    · exact yp
  have lam:2*x*y/7=4/119:=by rw [xy];nlinarith only [ys]
  change conjecturedBound 2 b=2*x*y/7 ∧ 2*x*y/7<randomRobust 2 b at e
  rw [lam] at e
  exact ⟨bp,bn,rho_psd b,rho_trace b bn,e.1,e.2⟩

#print axioms saturated_pair_nonneg
#print axioms two_pair_rank_two_counterexample
#print axioms clarisse_II2_rank_two_counterexample
end
end ClarisseII2All
