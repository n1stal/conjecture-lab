module
public import ClarisseII2Scalar
public import ClarisseII2Face

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000


/-- Actual filtering by the two local diagonal matrices with entries
√a_i. This is a product-local operation on coefficient vectors. -/
def filterVec(a:Fin 4→ℝ)(z:Vec):Vec:=
  fun p=>((Real.sqrt (a p.1)*Real.sqrt (a p.2):ℝ):ℂ)*z p

theorem filter_rank(a:Fin 4→ℝ){z:Vec}(h:rankK 3 z):rankK 3 (filterVec a z):=by
  obtain ⟨u,v,he⟩:=h
  refine ⟨fun s i=>(Real.sqrt (a i):ℂ)*u s i,fun s j=>(Real.sqrt (a j):ℂ)*v s j,?_⟩
  ext p
  rcases p with ⟨i,j⟩
  rw [he]
  simp only [filterVec,Complex.ofReal_mul,Finset.sum_apply,prodVec,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  ring

theorem filter_diag(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec)(i:Fin 4):
    filterVec a z (i,i)=(a i:ℂ)*z (i,i):=by
  unfold filterVec
  rw [Real.mul_self_sqrt (ha i)]

theorem filter_coord_norm(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec)(p:Fin 4×Fin 4):
    normSq (filterVec a z p)=a p.1*a p.2*normSq (z p):=by
  unfold filterVec
  rw [Complex.normSq_mul]
  have h:(normSq ((Real.sqrt (a p.1)*Real.sqrt (a p.2):ℝ):ℂ))=a p.1*a p.2:=by
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,add_zero]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (ha p.1),Real.mul_self_sqrt (ha p.2)]
  rw [h]

theorem filter_trace_norm(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec):
    normSq (vecTrace (filterVec a z))=
      ∑i:Fin 4,∑j:Fin 4,a i*a j*(dyad z z (i,i) (j,j)).re:=by
  unfold vecTrace
  simp_rw [filter_diag a ha]
  let t:ℂ:=∑i:Fin 4,(a i:ℂ)*z (i,i)
  have te:normSq t=(t*conj t).re:=by rw [Complex.mul_conj,Complex.ofReal_re]
  change normSq t=_
  rw [te]
  unfold t
  rw [map_sum,Finset.sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal,dyad_apply]
  have e:(a i:ℂ)*z (i,i)*((a j:ℂ)*conj (z (j,j)))=
    ((a i*a j:ℝ):ℂ)*(z (i,i)*conj (z (j,j))) :=by push_cast;ring
  rw [e]
  simp [Complex.mul_re]

/-- Real linear evaluation of actual density matrix entries. -/
def entryReal(p q:Fin 4×Fin 4):State→ₗ[ℝ]ℝ where
  toFun X:=(X p q).re
  map_add' X Y:=by simp [Matrix.add_apply,Complex.add_re]
  map_smul' r X:=by simp [Matrix.smul_apply,Complex.smul_re]

def traceGap(a:Fin 4→ℝ):State→ₗ[ℝ]ℝ:=
  (∑p:Fin 4×Fin 4,(a p.1*a p.2) • entryReal p p) -
    (1/3:ℝ) • (∑i:Fin 4,∑j:Fin 4,(a i*a j) • entryReal (i,i) (j,j))

def weightedPair(a:Fin 4→ℝ)(i j:Fin 4):State→ₗ[ℝ]ℝ:=
  (a i*a j) • (entryReal (i,i) (j,j) - entryReal (i,j) (i,j))

def weightedAlt(a:Fin 4→ℝ):State→ₗ[ℝ]ℝ:=
  weightedPair a 0 1+weightedPair a 2 3-weightedPair a 0 2-weightedPair a 1 3

theorem traceGap_apply(a:Fin 4→ℝ)(X:State):
    traceGap a X=(∑p:Fin 4×Fin 4,a p.1*a p.2*(X p p).re)-
       (1/3)*(∑i:Fin 4,∑j:Fin 4,a i*a j*(X (i,i) (j,j)).re):=by
  simp [traceGap,entryReal,LinearMap.sum_apply,smul_eq_mul]
theorem weightedPair_apply(a:Fin 4→ℝ)(X:State)(i j:Fin 4):
    weightedPair a i j X=a i*a j*((X (i,i) (j,j)).re-(X (i,j) (i,j)).re):=by
  simp [weightedPair,entryReal,smul_eq_mul]

theorem traceGap_ray(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec):
    traceGap a (dyad z z)=mass (filterVec a z)-normSq (vecTrace (filterVec a z))/3:=by
  rw [traceGap_apply,filter_trace_norm a ha]
  unfold mass
  simp_rw [filter_coord_norm a ha]
  simp_rw [dyad_apply,Complex.mul_conj,Complex.ofReal_re]
  ring

theorem gap_ray_nonneg(a:Fin 4→ℝ)(ha:∀i,0≤a i){z:Vec}(hz:rankK 3 z):
    0≤traceGap a (dyad z z):=by
  rw [traceGap_ray a ha]
  linarith [trace_bound (filterVec a z) (filter_rank a hz)]

theorem weightedPair_ray(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec)(i j:Fin 4):
    weightedPair a i j (dyad z z)=pairGap (filterVec a z) i j:=by
  rw [weightedPair_apply]
  unfold pairGap
  rw [filter_diag a ha,filter_diag a ha,filter_coord_norm a ha,dyad_apply,dyad_apply,map_mul,Complex.conj_ofReal,Complex.mul_conj,Complex.ofReal_re]
  have e:(a i:ℂ)*z (i,i)*((a j:ℂ)*conj (z (j,j)))=
    ((a i*a j:ℝ):ℂ)*(z (i,i)*conj (z (j,j))) :=by push_cast;ring
  rw [e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem weightedAlt_ray(a:Fin 4→ℝ)(ha:∀i,0≤a i)(z:Vec):
    weightedAlt a (dyad z z)=alternatingMoment (filterVec a z):=by
  simp only [weightedAlt,LinearMap.add_apply,LinearMap.sub_apply,weightedPair_ray a ha,alternatingMoment]

/-- Any true Schmidt-number-three state on a saturated diagonal-filter
hyperplane must satisfy its independent four-index moment identity. -/
theorem face_moment(a:Fin 4→ℝ)(ha:∀i,0≤a i){X:State}(hx:schmidtK 3 X)
    (hg:traceGap a X=0):weightedAlt a X=0:=by
  obtain ⟨N,w,z,hw,hz,he⟩:=hx
  rw [he,map_sum] at hg
  simp only [map_smul,smul_eq_mul] at hg
  have hnon(i:Fin N):0≤w i*traceGap a (dyad (z i) (z i)):=
    mul_nonneg (hw i) (gap_ray_nonneg a ha (hz i))
  have hzero(i:Fin N):w i*traceGap a (dyad (z i) (z i))=0:=
    (sum_eq_zero_iff_of_nonneg (fun i _=>hnon i)).mp hg i (mem_univ i)
  rw [he,map_sum]
  apply sum_eq_zero
  intro i _
  simp only [map_smul,smul_eq_mul]
  rcases mul_eq_zero.mp (hzero i) with h|h
  · simp [h]
  · rw [traceGap_ray a ha] at h
    have e:normSq (vecTrace (filterVec a (z i)))=3*mass (filterVec a (z i)):=by linarith
    rw [weightedAlt_ray a ha,saturated_alternating_moment (filter_rank a (hz i)) e,mul_zero]

theorem gap_identity(a:Fin 4→ℝ):
    traceGap a (1:State)=filtDenominator a/3:=by
  norm_num [traceGap_apply,filtDenominator,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.one_apply]
  ring

theorem gap_projector(a b:Fin 4→ℝ):
    traceGap a (dyad (diagVec b) (diagVec b))=
      ∑i,a i^2*(b i)^2-(∑i,a i*b i)^2/3:=by
  norm_num [traceGap_apply,Fintype.sum_prod_type,Fin.sum_univ_four,diagVec,dyad_apply,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem gap_noise(a:Fin 4→ℝ):
    traceGap a counterState=(optimalL*filtDenominator a-filtNumerator a)/3:=by
  rw [counterState,map_add,map_smul,smul_eq_mul,noiseRho,gap_projector,gap_identity]
  unfold filtNumerator
  ring

theorem all_filters_nonneg(a:Fin 4→ℝ):0≤traceGap a counterState:=by
  rw [gap_noise]
  exact div_nonneg (sub_nonneg.mpr (global_bound a)) (by norm_num)

theorem selected_gap:traceGap filterWeights counterState=0:=by
  rw [gap_noise,optimal_eq,sub_self,zero_div]

theorem pair_noise(a:Fin 4→ℝ)(i j:Fin 4)(h:i≠j):
    weightedPair a i j counterState=a i*a j*(amplitudes i*amplitudes j-optimalL):=by
  rw [weightedPair_apply]
  unfold counterState noiseRho
  have h1:(i,i)≠(j,j):=fun e=>h (Prod.mk.inj e).1
  simp [Matrix.add_apply,Matrix.smul_apply,Complex.smul_re,Complex.add_re,dyad_apply,
    Matrix.one_apply,diagVec,h,h1,Complex.mul_re]

theorem alt_noise:weightedAlt filterWeights counterState=
    (2*optimalT-1)^2/10-optimalL*(optimalT-1)^2:=by
  simp only [weightedAlt,LinearMap.add_apply,LinearMap.sub_apply,
    pair_noise _ 0 1 (by decide),pair_noise _ 2 3 (by decide),pair_noise _ 0 2 (by decide),pair_noise _ 1 3 (by decide)]
  norm_num [filterWeights,amplitudes]
  have hs:Real.sqrt (10:ℝ)≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq:=Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  field_simp [hs]
  nlinarith only [hsq,mul_eq_mul_left_iff (a:=Real.sqrt 10^2) (b:=(2*optimalT-1)^2) (c:=(10:ℝ))]

/-- The exact candidate white-noise state passes the entire conjectured
filter family, but fails actual Schmidt number three. -/
theorem counter_not_SN3:¬schmidtK 3 counterState:=by
  intro h
  have hm:=face_moment filterWeights (fun i=>(filterWeights_pos i).le) h selected_gap
  rw [alt_noise] at hm
  exact impossible_moment (sub_eq_zero.mp hm)

theorem counter_rho_trace:noiseRho.trace=1:=by
  rw [noiseRho,trace_dyad,linf_mass,amp_mass,Complex.ofReal_one]
theorem counter_rho_psd:noiseRho.PosSemidef:=Matrix.posSemidef_vecMulVec_self_star _
theorem counter_state_psd:counterState.PosSemidef:=by
  unfold counterState
  exact counter_rho_psd.add (Matrix.PosSemidef.smul Matrix.PosSemidef.one (lambda_range.1.le))

#print axioms counter_not_SN3
#print axioms all_filters_nonneg
#print axioms face_moment
end
end ClarisseII2
