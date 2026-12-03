module
public import ClarisseII2GeneralFace

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {J:Type*}[Fintype J][DecidableEq J]

def filterVec(a:J→ℝ)(z:Vec J):Vec J:=
  fun p=>((Real.sqrt (a p.1)*Real.sqrt (a p.2):ℝ):ℂ)*z p

theorem filter_rank(k:ℕ)(a:J→ℝ){z:Vec J}(h:rankK k z):rankK k (filterVec a z):=by
  obtain ⟨u,v,he⟩:=h
  refine ⟨fun s i=>(Real.sqrt (a i):ℂ)*u s i,fun s j=>(Real.sqrt (a j):ℂ)*v s j,?_⟩
  ext p
  rcases p with ⟨i,j⟩
  rw [he]
  simp only [filterVec,Complex.ofReal_mul,Finset.sum_apply,prodVec,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  ring

theorem filter_diag(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J)(i:J):
    filterVec a z (i,i)=(a i:ℂ)*z (i,i):=by
  unfold filterVec
  rw [Real.mul_self_sqrt (ha i)]

theorem filter_coord_norm(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J)(p:J×J):
    normSq (filterVec a z p)=a p.1*a p.2*normSq (z p):=by
  unfold filterVec
  rw [Complex.normSq_mul]
  have h:(normSq ((Real.sqrt (a p.1)*Real.sqrt (a p.2):ℝ):ℂ))=a p.1*a p.2:=by
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,add_zero]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (ha p.1),Real.mul_self_sqrt (ha p.2)]
  rw [h]

theorem filter_trace_norm(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J):
    normSq (vecTrace (filterVec a z))=
      ∑i:J,∑j:J,a i*a j*(dyad z z (i,i) (j,j)).re:=by
  unfold vecTrace
  simp_rw [filter_diag a ha]
  let t:ℂ:=∑i:J,(a i:ℂ)*z (i,i)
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

def entryReal(p q:J×J):State J→ₗ[ℝ]ℝ where
  toFun X:=(X p q).re
  map_add' X Y:=by simp [Matrix.add_apply,Complex.add_re]
  map_smul' r X:=by simp [Matrix.smul_apply,Complex.smul_re]

def traceGap(k:ℕ)(a:J→ℝ):State J→ₗ[ℝ]ℝ:=
  (∑p:J×J,(a p.1*a p.2) • entryReal p p) -
    (1/(k:ℝ)) • (∑i:J,∑j:J,(a i*a j) • entryReal (i,i) (j,j))

def weightedPair(a:J→ℝ)(i j:J):State J→ₗ[ℝ]ℝ:=
  (a i*a j) • (entryReal (i,i) (j,j) - entryReal (i,j) (i,j))

def weightedAlt(a:J→ℝ)(i j h l:J):State J→ₗ[ℝ]ℝ:=
  weightedPair a i j+weightedPair a h l-weightedPair a i h-weightedPair a j l

theorem traceGap_apply(k:ℕ)(a:J→ℝ)(X:State J):
    traceGap k a X=(∑p:J×J,a p.1*a p.2*(X p p).re)-
       (1/(k:ℝ))*(∑i:J,∑j:J,a i*a j*(X (i,i) (j,j)).re):=by
  simp [traceGap,entryReal,LinearMap.sum_apply,smul_eq_mul]
theorem weightedPair_apply(a:J→ℝ)(X:State J)(i j:J):
    weightedPair a i j X=a i*a j*((X (i,i) (j,j)).re-(X (i,j) (i,j)).re):=by
  simp [weightedPair,entryReal,smul_eq_mul]

theorem traceGap_ray(k:ℕ)(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J):
    traceGap k a (dyad z z)=mass (filterVec a z)-normSq (vecTrace (filterVec a z))/(k:ℝ):=by
  rw [traceGap_apply,filter_trace_norm a ha]
  unfold mass
  simp_rw [filter_coord_norm a ha]
  simp_rw [dyad_apply,Complex.mul_conj,Complex.ofReal_re]
  ring

theorem gap_ray_nonneg(k:ℕ)(hk:0<k)(a:J→ℝ)(ha:∀i,0≤a i){z:Vec J}(hz:rankK k z):
    0≤traceGap k a (dyad z z):=by
  rw [traceGap_ray k a ha]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (show 0<(k:ℝ) by exact_mod_cast hk)).2
  rw [mul_comm]
  exact trace_rankK_bound k (filterVec a z) (filter_rank k a hz)

theorem weightedPair_ray(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J)(i j:J):
    weightedPair a i j (dyad z z)=pairGap (filterVec a z) i j:=by
  rw [weightedPair_apply]
  unfold pairGap
  rw [filter_diag a ha,filter_diag a ha,filter_coord_norm a ha,dyad_apply,dyad_apply,map_mul,Complex.conj_ofReal,Complex.mul_conj,Complex.ofReal_re]
  have e:(a i:ℂ)*z (i,i)*((a j:ℂ)*conj (z (j,j)))=
    ((a i*a j:ℝ):ℂ)*(z (i,i)*conj (z (j,j))) :=by push_cast;ring
  rw [e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem weightedAlt_ray(a:J→ℝ)(ha:∀i,0≤a i)(z:Vec J)(i j h l:J):
    weightedAlt a i j h l (dyad z z)=alternatingMoment (filterVec a z) i j h l:=by
  simp only [weightedAlt,LinearMap.add_apply,LinearMap.sub_apply,weightedPair_ray a ha,alternatingMoment]

theorem face_moment(k:ℕ)(hk:0<k)(hd:Fintype.card J=k+1)(a:J→ℝ)(ha:∀i,0≤a i)
    {X:State J}(hx:schmidtK k X)(hg:traceGap k a X=0)
    (i j h l:J)(hij:i≠j)(hhl:h≠l)(hih:i≠h)(hjl:j≠l):
    weightedAlt a i j h l X=0:=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨N,w,z,hw,hz,he⟩:=hx
  rw [he,map_sum] at hg
  simp only [map_smul,smul_eq_mul] at hg
  have hnon(s:Fin N):0≤w s*traceGap k a (dyad (z s) (z s)):=
    mul_nonneg (hw s) (gap_ray_nonneg k hk a ha (hz s))
  have hzero(s:Fin N):w s*traceGap k a (dyad (z s) (z s))=0:=
    (sum_eq_zero_iff_of_nonneg (fun s _=>hnon s)).mp hg s (mem_univ s)
  rw [he,map_sum]
  apply sum_eq_zero
  intro s _
  simp only [map_smul,smul_eq_mul]
  rcases mul_eq_zero.mp (hzero s) with e|e
  · simp [e]
  · rw [traceGap_ray k a ha] at e
    have e2:normSq (vecTrace (filterVec a (z s)))=(k:ℝ)*mass (filterVec a (z s)):=by
      rw [mul_comm]
      apply (div_eq_iff hkR.ne').1
      linarith
    rw [weightedAlt_ray a ha,saturated_alternating_moment k hk hd
      (filter_rank k a (hz s)) e2 i j h l hij hhl hih hjl,mul_zero]

theorem gap_identity(k:ℕ)(hk:0<k)(a:J→ℝ):
    traceGap k a (1:State J)=denominator k a/(k:ℝ):=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  rw [traceGap_apply]
  have e1:(∑p:J×J,a p.1*a p.2*((1:State J) p p).re)=(∑i:J,a i)^2:=by
    simp only [Matrix.one_apply_eq,Complex.one_re,mul_one,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul,pow_two]
  have e2:(∑i:J,∑j:J,a i*a j*((1:State J) (i,i) (j,j)).re)=∑i:J,(a i)^2:=by
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp [Matrix.one_apply,pow_two]
    · intro j _ hji
      have h:(i,i)≠(j,j):=fun e=>hji (Prod.mk.inj e).1.symm
      simp [Matrix.one_apply_ne h]
    · simp
  rw [e1,e2,denominator]
  field_simp [hkR.ne']

theorem gap_projector(k:ℕ)(a b:J→ℝ):
    traceGap k a (rho b)=
       ∑i:J,a i^2*(b i)^2-(∑i:J,a i*b i)^2/(k:ℝ):=by
  rw [rho,traceGap_apply]
  have e1:(∑p:J×J,a p.1*a p.2*(dyad (diagVec b) (diagVec b) p p).re)=
      ∑i:J,a i^2*(b i)^2:=by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · rw [dyad_apply,diagVec_diag,Complex.mul_conj]
      simp [Complex.normSq_apply,pow_two]
    · intro j _ hji
      rw [dyad_apply,diagVec_offdiag _ _ hji.symm,zero_mul,Complex.zero_re,mul_zero]
    · simp
  have e2:(∑i:J,∑j:J,a i*a j*(dyad (diagVec b) (diagVec b) (i,i) (j,j)).re)=
       (∑i:J,a i*b i)^2:=by
    rw [pow_two,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [dyad_apply,diagVec_diag,diagVec_diag,Complex.conj_ofReal]
    simp [Complex.mul_re]
    ring
  rw [e1,e2]
  ring

theorem gap_noise(k:ℕ)(hk:0<k)(a b:J→ℝ)(lam:ℝ):
    traceGap k a (noise b lam)=(lam*denominator k a-numerator k b a)/(k:ℝ):=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  rw [noise,map_add,map_smul,smul_eq_mul,gap_projector,gap_identity k hk]
  unfold numerator
  field_simp [hkR.ne']
  ring

theorem pair_noise(a b:J→ℝ)(lam:ℝ)(i j:J)(h:i≠j):
    weightedPair a i j (noise b lam)=a i*a j*(b i*b j-lam):=by
  rw [weightedPair_apply]
  unfold noise rho
  have h1:(i,i)≠(j,j):=fun e=>h (Prod.mk.inj e).1
  simp [Matrix.add_apply,Matrix.smul_apply,Complex.smul_re,Complex.add_re,dyad_apply,
    Matrix.one_apply,diagVec,h,h1,Complex.mul_re]

/-- General two-group moment forced by physical Schmidt-k decomposition
of the selected white-noise state, for four actual distinct coordinates. -/
theorem two_group_moment(k:ℕ)(hk:0<k)(hd:Fintype.card J=k+1)
    (a b:J→ℝ)(lam:ℝ)(ha:∀i,0≤a i)
    (hopt:numerator k b a=lam*denominator k a)
    (hsn:schmidtK k (noise b lam))
    (i j h l:J)(hij:i≠j)(hhl:h≠l)(hih:i≠h)(hjl:j≠l)
    (haij:a i=a j)(hahl:a h=a l)(hbij:b i=b j)(hbhl:b h=b l):
    (a i*b i-a h*b h)^2=lam*(a i-a h)^2:=by
  have g:traceGap k a (noise b lam)=0:=by rw [gap_noise k hk,hopt,sub_self,zero_div]
  have m:=face_moment k hk hd a ha hsn g i j h l hij hhl hih hjl
  simp only [weightedAlt,LinearMap.add_apply,LinearMap.sub_apply,pair_noise a b lam i j hij,
    pair_noise a b lam h l hhl,pair_noise a b lam i h hih,pair_noise a b lam j l hjl] at m
  rw [←haij,←hahl,←hbij,←hbhl] at m
  linear_combination m

#print axioms two_group_moment
#print axioms face_moment
end
end ClarisseII2All
