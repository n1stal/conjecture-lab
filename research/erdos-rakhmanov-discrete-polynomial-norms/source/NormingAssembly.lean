module
public import NormingLiftMatrix

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Matrix
open scoped BigOperators Matrix

/-- Low trace error: only the finite dimension lost from the true low-degree
space bounds its rank. -/
private theorem low_error_trace {N M D b r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (X : Submodule ℂ (Polynomial ℂ))
    (hXD : X≤Polynomial.degreeLT ℂ (D+1))
    (hb : Module.finrank ℂ X=b)
    (hinj : Function.Injective (fun P:X=>sampleVec g nodes P))
    (hM : 0<M) (hDM : 4*D<M) (hr : D+1-b≤r)
    (A : Matrix (Fin M) (Fin N) ℂ)
    (K : ℝ) (hK : 1≤K) (hA : RowBound A K)
    (hrep : ∀ P:X, A.mulVec (sampleVec g nodes P)=
      fun a=>(P:Polynomial ℂ).eval (point g (gridAngle M a))) :
    ‖(recoveryMatrix A * lowMatrix g nodes D r).trace-(bandCount D r:ℂ)‖≤8*K := by
  classical
  let U : Submodule ℂ (Ambient N M → ℂ) := lowSpace g nodes D
  let V : Submodule ℂ (Ambient N M → ℂ) := X.map (ambientLinear g nodes)
  let T := recoveryMatrix A
  let H := lowMatrix (M:=M) g nodes D r
  let L := T-1
  let B := L*H
  let F : U →ₗ[ℂ] (Ambient N M → ℂ) := L.mulVecLin.comp U.subtype
  have hVU : V≤U := Submodule.map_mono hXD
  have hVdim : Module.finrank ℂ V=b :=
    (ambient_map_finrank (M:=M) g nodes X hinj).trans hb
  have hUdim : Module.finrank ℂ U≤D+1 := low_finrank_le (M:=M) g nodes
  have hfix : ∀ v∈V,T.mulVec v=v := fun _ hv=>
    recoveryMatrix_fixes g nodes X A hrep hv
  have hker : V.comap U.subtype ≤ LinearMap.ker F := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    change (T-1).mulVec (v:Ambient N M → ℂ)=0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hfix v hv,sub_self]
  have hdim : Module.finrank ℂ (V.comap U.subtype)=b :=
    (Submodule.comapSubtypeEquivOfLe hVU).finrank_eq.trans hVdim
  have hFdim : Module.finrank ℂ (LinearMap.range F)≤r := by
    have h1 := F.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_mono hker
    rw [hdim] at h2
    omega
  have hRange : LinearMap.range B.mulVecLin≤LinearMap.range F := by
    intro w hw
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hw
    apply LinearMap.mem_range.mpr
    refine ⟨⟨H.mulVec v,lowMatrix_mulVec_mem g nodes v⟩,?_⟩
    change L.mulVec (H.mulVec v)= (L*H).mulVec v
    exact Matrix.mulVec_mulVec _ _ _
  have hBdim : Module.finrank ℂ (LinearMap.range B.mulVecLin)≤r :=
    (Submodule.finrank_mono hRange).trans hFdim
  have hBker : Fintype.card (Ambient N M) -
      Module.finrank ℂ (LinearMap.ker B.mulVecLin)≤r := by
    have h := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h
    omega
  have hrowT : RowBound T K := recoveryMatrix_rowBound hA hK
  have hrowH : RowBound H (4/((r+1:ℕ):ℝ)) :=
    lowMatrix_rowBound g nodes hM (by omega)
  have hrowB : RowBound B ((K+1)*(4/((r+1:ℕ):ℝ))) :=
    rowBound_mul (rowBound_sub_identity hrowT) hrowH (by linarith) (by positivity)
  have htrace := trace_norm_le_of_kernel B (LinearMap.ker B.mulVecLin)
    (fun v hv=>LinearMap.mem_ker.mp hv) hBker hrowB (mul_nonneg (by linarith) (by positivity))
  have hEq : B.trace=(T*H).trace-(bandCount D r:ℂ) := by
    change ((T-1)*H).trace=_
    rw [sub_mul,one_mul,Matrix.trace_sub,lowMatrix_trace g nodes hM hDM]
  rw [hEq] at htrace
  change ‖(T*H).trace-(bandCount D r:ℂ)‖≤8*K
  have hrR : (r:ℝ)/((r+1:ℕ):ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity : 0<((r+1:ℕ):ℝ))).2
    push_cast
    linarith
  calc
    _≤(r:ℝ)*((K+1)*(4/((r+1:ℕ):ℝ))) := htrace
    _=(r:ℝ)/((r+1:ℕ):ℝ)*(4*(K+1)) := by ring
    _≤1*(4*(K+1)) := mul_le_mul_of_nonneg_right hrR (by linarith)
    _≤8*K := by linarith

/-- High trace via a rectangular cyclic trace on the original coordinates,
whose kernel contains the exact sampled subspace. -/
private theorem high_trace {N M D b r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (X : Submodule ℂ (Polynomial ℂ))
    (hXD : X≤Polynomial.degreeLT ℂ (D+1))
    (hb : Module.finrank ℂ X=b)
    (hinj : Function.Injective (fun P:X=>sampleVec g nodes P))
    (hM : 0<M) (hDM : 4*D<M) (hr : N-b≤r)
    (A : Matrix (Fin M) (Fin N) ℂ)
    (K : ℝ) (hK : 1≤K) (hA : RowBound A K)
    (hrep : ∀ P:X, A.mulVec (sampleVec g nodes P)=
      fun a=>(P:Polynomial ℂ).eval (point g (gridAngle M a))) :
    ‖(recoveryMatrix A * highMatrix g nodes D r).trace‖≤4*K := by
  classical
  let H := highMatrix (M:=M) g nodes D r
  let T := recoveryMatrix A
  let B := extractOriginal N M * H * extendRecovery A
  let V : Submodule ℂ (Fin N → ℂ) := X.map (sampleLinear g nodes)
  have hVdim : Module.finrank ℂ V=b :=
    (sample_map_finrank g nodes X hinj).trans hb
  have hker : ∀ v∈V,B.mulVec v=0 := by
    intro v hv
    obtain ⟨P,hP,rfl⟩ := Submodule.mem_map.mp hv
    have hp : ambientVec (M:=M) g nodes P∈lowSpace g nodes D :=
      Submodule.mem_map.mpr ⟨P,hXD hP,rfl⟩
    change ((extractOriginal N M * H)*extendRecovery A).mulVec
      (sampleVec g nodes P)=0
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      extendRecovery_reproduces g nodes X A hrep ⟨P,hP⟩,
      highMatrix_kills_low g nodes hM hDM hp,Matrix.mulVec_zero]
  have hBker : Fintype.card (Fin N)-Module.finrank ℂ V≤r := by
    rw [Fintype.card_fin,hVdim]
    exact hr
  have hrowH : RowBound H (4/((r+1:ℕ):ℝ)) :=
    highMatrix_rowBound g nodes hM (by omega)
  have hrowB : RowBound B (4/((r+1:ℕ):ℝ)*K) := by
    simpa only [B,one_mul] using rowBound_mul
      (rowBound_mul (extractOriginal_rowBound N M) hrowH (by norm_num) (by positivity))
      (extendRecovery_rowBound hA hK) (by positivity) (by linarith)
  have htrace := trace_norm_le_of_kernel B V hker hBker hrowB (mul_nonneg (by positivity) (by linarith))
  have hEq : (T*H).trace=B.trace := by
    change ((extendRecovery A * extractOriginal N M)*H).trace=_
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  change ‖(T*H).trace‖≤4*K
  rw [hEq]
  have hrR : (r:ℝ)/((r+1:ℕ):ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity : 0<((r+1:ℕ):ℝ))).2
    push_cast
    linarith
  calc
    _ ≤ (r:ℝ)*(4/((r+1:ℕ):ℝ)*K) := htrace
    _ = (r:ℝ)/((r+1:ℕ):ℝ)*(4*K) := by ring
    _ ≤ 1*(4*K) := mul_le_mul_of_nonneg_right hrR (by linarith)
    _ = 4*K := one_mul _

/-- The small antisymmetric edge-test trace uses entrywise bounds, not rank. -/
private theorem signed_trace {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M)
    (A : Matrix (Fin M) (Fin N) ℂ) (K : ℝ) (hA : RowBound A K) :
    ‖((lowMatrix (M:=M) g nodes D r-highMatrix g nodes D r)*recoveryMatrix A).trace‖
      ≤40*K := by
  classical
  let L := lowMatrix (M:=M) g nodes D r
  let H := highMatrix (M:=M) g nodes D r
  let E := L-H
  let T := recoveryMatrix A
  have he : (E*T).trace =
      ∑ i : Fin N, ∑ a : Fin M, E (Sum.inl i) (Sum.inr a)*A a i := by
    unfold Matrix.trace
    simp only [Matrix.diag,Matrix.mul_apply,Fintype.sum_sum_type,E,L,H,T,Matrix.sub_apply,
      lowMatrix_inl,highMatrix_inl,sub_self,zero_mul,Finset.sum_const_zero,zero_add,
      recoveryMatrix_inr_col,mul_zero,recoveryMatrix_inl_col,extendRecovery,
      add_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rfl
  change ‖(E*T).trace‖≤40*K
  rw [he]
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  calc
    ‖∑ i : Fin N, ∑ a : Fin M, E (Sum.inl i) (Sum.inr a)*A a i‖ ≤
        ∑ i : Fin N, ‖∑ a : Fin M, E (Sum.inl i) (Sum.inr a)*A a i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ a : Fin M, ‖E (Sum.inl i) (Sum.inr a)‖*‖A a i‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_mul] using norm_sum_le Finset.univ
        (fun a:Fin M=>E (Sum.inl i) (Sum.inr a)*A a i)
    _ ≤ ∑ i : Fin N, ∑ a : Fin M, (40/(M:ℝ))*‖A a i‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right
        (edgeMatrix_entry_bound g nodes hM (Sum.inl i) a) (norm_nonneg _)
    _ = ∑ a : Fin M, (40/(M:ℝ))*(∑ i,‖A a i‖) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _a : Fin M, (40/(M:ℝ))*K := Finset.sum_le_sum fun a _=>
      mul_le_mul_of_nonneg_left (hA a) (by positivity)
    _ = 40*K := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [hm.ne']

/-- Universal finite-rank logarithmic lower bound for every actual submodule.
Both norming geometries use the same native complex recovery matrix. -/
theorem normingBound_lower {N D b:ℕ} (g:ModeKind) (nodes:Fin N→ℝ)
    (X:Submodule ℂ (Polynomial ℂ)) (hXD:X≤Polynomial.degreeLT ℂ (D+1))
    (hb:Module.finrank ℂ X=b) (hb0:0<b) (hbN:b≤N)
    (hinj:Function.Injective (fun P:X=>sampleVec g nodes P))
    (K:ℝ) (hK:NormingBound g nodes X K) :
    1+Real.log (1+(D:ℝ)/((max (D+1-b) (N-b)+1:ℕ):ℝ))≤100*K := by
  classical
  let M := 8*D+1
  let r := max (D+1-b) (N-b)
  have hM : 0<M := by dsimp [M]; omega
  have hDM : 4*D<M := by dsimp [M]; omega
  have hK1 := normingBound_ge_one g nodes X hb hb0 hbN hinj K hK
  obtain ⟨A,hA,hrep⟩ := exists_recovery_rows (M:=M) g nodes X K hK (by linarith)
  let T := recoveryMatrix A
  let L := lowMatrix (M:=M) g nodes D r
  let H := highMatrix (M:=M) g nodes D r
  have hlo : ‖(T*L).trace-(bandCount D r:ℂ)‖≤8*K :=
    low_error_trace g nodes X hXD hb hinj hM hDM (le_max_left _ _) A K hK1 hA hrep
  have hhi : ‖(T*H).trace‖≤4*K :=
    high_trace g nodes X hXD hb hinj hM hDM (le_max_right _ _) A K hK1 hA hrep
  have hs : ‖((L-H)*T).trace‖≤40*K :=
    signed_trace g nodes hM A K hA
  have he : (bandCount D r:ℂ) =
      ((L-H)*T).trace+(T*H).trace-((T*L).trace-(bandCount D r:ℂ)) := by
    rw [sub_mul,Matrix.trace_sub,Matrix.trace_mul_comm L T,Matrix.trace_mul_comm H T]
    ring
  have hJ : ‖(bandCount D r:ℂ)‖≤52*K := calc
    _=‖((L-H)*T).trace+(T*H).trace-((T*L).trace-(bandCount D r:ℂ))‖ := congrArg norm he
    _≤‖((L-H)*T).trace+(T*H).trace‖+
      ‖(T*L).trace-(bandCount D r:ℂ)‖ := norm_sub_le _ _
    _≤ (‖((L-H)*T).trace‖+‖(T*H).trace‖)+
      ‖(T*L).trace-(bandCount D r:ℂ)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _≤52*K := by linarith
  rw [Complex.norm_natCast] at hJ
  exact log_bound_of_bandCount hK1 hJ

end ErdosDiscreteNorm
