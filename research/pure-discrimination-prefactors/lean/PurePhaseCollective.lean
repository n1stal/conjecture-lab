module
public import PurePhaseSpectral

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Topology Matrix ComplexOrder
open Finset Matrix Filter Set
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

variable {m:ℕ}[NeZero m]{Γ:Gram m}

def complexOne (a:ℂ):Hilbert 1:=WithLp.toLp 2 (fun _=>a)
lemma complexOne_inner (a b:ℂ):⟪complexOne a,complexOne b⟫_ℂ=star a*b := by
  rw [complexOne,complexOne,EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct,Fin.sum_univ_one,mul_comm]
lemma complexOne_norm_sq (a:ℂ):‖complexOne a‖^2=‖a‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [complexOne,Fin.sum_univ_one]

def phaseMatrixStep {p:Prior m}(Z:Fin m→Fin m→ℂ)
    (hZ:∀i j,(∑y:Fin m,star (Z y i)*Z y j)=weightedGram Γ p i j):
    WeightedStep Γ p where
  outcomes:=m
  dimension:=1
  vec y i:=complexOne (Z y i)
  gram i j:=by
    simp_rw [complexOne_inner]
    exact hZ i j

lemma phaseMatrixStep_posterior {p:Prior m}(Z:Fin m→Fin m→ℂ)
    (hZ:∀i j,(∑y:Fin m,star (Z y i)*Z y j)=weightedGram Γ p i j)
    (y i:Fin m):
    posterior (phaseMatrixStep Z hZ) y i=‖Z y i‖^2 :=
  complexOne_norm_sq _

/-- Actual collective square-root Gram rows for every complex phase
pattern. No assumption of geometric uniformity or real overlaps. -/
theorem phase_collective_measure (hm:2≤m){t:ℝ}(ht:0≤t)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=t)
    (hPSD:(Matrix.of Γ : Matrix (Fin m) (Fin m) ℂ).PosSemidef):
    ∃ M:WeightedStep Γ (uniformPrior m),
      collectiveError M≤((m-1:ℕ):ℝ)*(t/2+(m:ℝ)^5*t^2/2)^2 := by
  let A:Matrix (Fin m) (Fin m) ℂ:=Matrix.of Γ
  have hclose(i j:Fin m):‖(A-1) i j‖≤t:=by
    change ‖Γ i j-(1:Matrix (Fin m) (Fin m) ℂ) i j‖≤t
    by_cases he:i=j
    · subst j
      simp [hg i,Matrix.one_apply_eq,ht]
    · rw [Matrix.one_apply_ne he,sub_zero,hov i j he]
  obtain ⟨S,hS,hGap⟩:=phase_square_root_close hPSD ht hclose
  have hNorm(i j:Fin m)(hij:i≠j):‖S i j‖≤t/2+(m:ℝ)^5*t^2/2:=by
    have hGap' : ‖S i j-Γ i j/2‖≤(m:ℝ)^5*t^2/2:=hGap i j hij
    have hT:‖Γ i j/2‖=t/2:=by rw [norm_div,hov i j hij];norm_num
    calc
      _=‖(S i j-Γ i j/2)+Γ i j/2‖:=by congr 1;ring
      _≤‖S i j-Γ i j/2‖+‖Γ i j/2‖:=norm_add_le _ _
      _≤_:=by linarith only [hGap',hT]
  let c:ℝ:=1/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hc:0<c:=by positivity
  let Z(y i:Fin m):ℂ:=(Real.sqrt c:ℂ)*S y i
  have hZ(i j:Fin m):(∑y:Fin m,star (Z y i)*Z y j)=
      weightedGram Γ (uniformPrior m) i j := by
    have hterm(y:Fin m):star (Z y i)*Z y j=
        (c:ℂ)*(star (S y i)*S y j):=by
      unfold Z
      rw [star_mul]
      have hstar:star (Real.sqrt c:ℂ)=(Real.sqrt c:ℂ):=by simp
      rw [hstar]
      calc
        _=((Real.sqrt c:ℂ)*(Real.sqrt c:ℂ))*(star (S y i)*S y j):=by ring
        _=_:=by rw [←Complex.ofReal_mul,Real.mul_self_sqrt hc.le]
    simp_rw [hterm,←mul_sum]
    change (c:ℂ)*(Sᴴ*S) i j=_
    rw [hS]
    change (c:ℂ)*Γ i j=((Real.sqrt c*Real.sqrt c:ℝ):ℂ)*Γ i j
    rw [Real.mul_self_sqrt hc.le]
  let M:=phaseMatrixStep Z hZ
  have hPost(y i:Fin m):posterior M y i=c*‖S y i‖^2:=by
    change posterior (phaseMatrixStep Z hZ) y i=_
    rw [phaseMatrixStep_posterior]
    unfold Z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hc.le]
  let D:ℝ:=t/2+(m:ℝ)^5*t^2/2
  have hD:0≤D:=by dsimp [D];positivity
  have hrow(y:Fin m):mapError (posterior M y)≤((m-1:ℕ):ℝ)*(c*D^2):=by
    have hE:=mapError_le_label (posterior M y) y
    have hEeq:mass (posterior M y)-posterior M y y=
        ∑i∈(univ:Finset (Fin m)).erase y,posterior M y i:=by
      unfold mass
      rw [←sum_erase_add _ _ (mem_univ y)]
      ring
    rw [hEeq] at hE
    calc
      _≤∑i∈(univ:Finset (Fin m)).erase y,posterior M y i:=hE
      _≤∑i∈(univ:Finset (Fin m)).erase y,c*D^2:=by
        apply sum_le_sum
        intro i hi
        rw [hPost]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hNorm y i (Ne.symm (ne_of_mem_erase hi))) 2) hc.le
      _=_:=by rw [sum_const,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨M,?_⟩
  unfold collectiveError
  calc
    _≤∑y:Fin m,((m-1:ℕ):ℝ)*(c*D^2):=sum_le_sum fun y _=>hrow y
    _=((m-1:ℕ):ℝ)*D^2:=by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold c
      field_simp <;> ring
    _=_:=rfl

lemma phase_power_norm {r:ℝ}(N:ℕ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    {i j:Fin m}(hij:i≠j):‖powerGram Γ N i j‖=r^N := by
  unfold powerGram
  rw [norm_pow,hov i j hij]

theorem phase_collective_error_lower {r:ℝ}(hr:0≤r)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)(N:ℕ)
    (M:WeightedStep (powerGram Γ N) (uniformPrior m)):
    r^(2*N)*(((m-1:ℕ):ℝ)/4)≤denominator m (r^N)*collectiveError M := by
  let P:=Plan.branch M (fun y=>Plan.done (posterior M y))
  have h:=actual_plan_error_lower P (uniform_nonneg m)
      (powerGram_unit hg N) (pow_nonneg hr _)
      (fun i j hij=>phase_power_norm N hov hij)
  change (r^N)^(2*1)*C (uniformPrior m)≤
    denominator m ((r^N)^1)*collectiveError M at h
  rw [pow_one,uniform_C,←pow_mul] at h
  simpa [Nat.mul_comm N 2] using h

def phaseCollectiveBound (m:ℕ)(r:ℝ)(N:ℕ):ℝ :=
  ((m-1:ℕ):ℝ)*(1/2+(m:ℝ)^5*r^N/2)^2

theorem phase_physical_collective_upper {d:ℕ}(hm:2≤m)(ψ:Fin m→Hilbert d)
    {r:ℝ}(hr:0<r)(hg:unitGram (actualGram ψ))
    (hov:∀i j:Fin m,i≠j→‖actualGram ψ i j‖=r)(N:ℕ):
    ∃ M:WeightedStep (powerGram (actualGram ψ) N) (uniformPrior m),
      collectiveError M/r^(2*N)≤phaseCollectiveBound m r N := by
  have hPSD:(Matrix.of (powerGram (actualGram ψ) N) : Matrix (Fin m) (Fin m) ℂ).PosSemidef:=by
    rw [←tensorPowerGram ψ N]
    exact physicalGramMatrix_psd (tensorPowerKet N ψ)
  obtain ⟨M,hM⟩:=phase_collective_measure hm (pow_nonneg hr.le N)
    (powerGram_unit hg N) (fun i j hij=>phase_power_norm N hov hij) hPSD
  refine ⟨M,?_⟩
  apply (div_le_iff₀ (pow_pos hr _)).mpr
  calc
    _≤((m-1:ℕ):ℝ)*(r^N/2+(m:ℝ)^5*(r^N)^2/2)^2:=hM
    _=phaseCollectiveBound m r N*r^(2*N):=by
      unfold phaseCollectiveBound
      rw [show 2*N=N*2 by omega,pow_mul]
      ring

lemma phaseCollectiveBound_tendsto {r:ℝ}(hr:0<r)(hr1:r<1)(m:ℕ):
    Tendsto (phaseCollectiveBound m r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) := by
  have hp:=tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have h:Tendsto (fun N:ℕ=>(1/2:ℝ)+(m:ℝ)^5*r^N/2) atTop (𝓝 (1/2:ℝ)):=by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).add
      ((hp.const_mul ((m:ℝ)^5)).div_const 2)
  have hh: Tendsto (fun N:ℕ=>((m-1:ℕ):ℝ)*((1/2:ℝ)+(m:ℝ)^5*r^N/2)^2) atTop
      (𝓝 (((m-1:ℕ):ℝ)*(1/2:ℝ)^2)) := (h.pow 2).const_mul _
  have he:((m-1:ℕ):ℝ)*(1/2:ℝ)^2=((m-1:ℕ):ℝ)/4:=by ring
  rw [he] at hh
  exact hh

def phaseCollectiveValues (Γ:Gram m)(r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun M:WeightedStep (powerGram Γ N) (uniformPrior m)=>
    collectiveError M/r^(2*N))
def phaseCollectiveNormalized (Γ:Gram m)(r:ℝ)(N:ℕ):ℝ :=
  sInf (phaseCollectiveValues Γ r N)

theorem phase_collective_prefactor_limit {d:ℕ}(hm:2≤m)(ψ:Fin m→Hilbert d)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hg:unitGram (actualGram ψ))
    (hov:∀i j:Fin m,i≠j→‖actualGram ψ i j‖=r):
    Tendsto (phaseCollectiveNormalized (actualGram ψ) r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) := by
  let Γ:=actualGram ψ
  have nonempty(N:ℕ):(phaseCollectiveValues Γ r N).Nonempty:=by
    obtain ⟨M,hM⟩:=phase_physical_collective_upper hm ψ hr hg hov N
    exact ⟨_,⟨M,rfl⟩⟩
  have bdd(N:ℕ):BddBelow (phaseCollectiveValues Γ r N):=by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨M,rfl⟩:=hx
    exact div_nonneg (collectiveError_nonneg M) (pow_nonneg hr.le _)
  have lower(N:ℕ):(((m-1:ℕ):ℝ)/4)/denominator m (r^N)≤phaseCollectiveNormalized Γ r N:=by
    apply le_csInf (nonempty N)
    intro x hx
    obtain ⟨M,rfl⟩:=hx
    have h:=phase_collective_error_lower hr.le hg hov N M
    have hd:0<denominator m (r^N):=lt_of_lt_of_le (by norm_num) (denominator_ge_one m (pow_nonneg hr.le _))
    apply (div_le_div_iff₀ hd (pow_pos hr _)).mpr
    nlinarith only [h]
  have upper(N:ℕ):phaseCollectiveNormalized Γ r N≤phaseCollectiveBound m r N:=by
    obtain ⟨M,hM⟩:=phase_physical_collective_upper hm ψ hr hg hov N
    exact (csInf_le (bdd N) ⟨M,rfl⟩).trans hM
  have hl:Tendsto (fun N:ℕ=>(((m-1:ℕ):ℝ)/4)/denominator m (r^N)) atTop
      (𝓝 (((m-1:ℕ):ℝ)/4)) := by
    have h:=(tendsto_const_nhds (x:=((m-1:ℕ):ℝ)/4)).div
      (denominator_tendsto hr.le hr1 m) (by norm_num)
    have he:((fun _:ℕ=>((m-1:ℕ):ℝ)/4)/(fun N:ℕ=>denominator m (r^N)))=
        (fun N:ℕ=>(((m-1:ℕ):ℝ)/4)/denominator m (r^N)):=by
      funext N
      exact Pi.div_apply _ _ _
    rw [he,div_one] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    (phaseCollectiveBound_tendsto hr hr1 m) lower upper

lemma phasePhysicalCollective_eq {d:ℕ}(ψ:Fin m→Hilbert d)(r:ℝ):
    physicalCollectiveNormalized ψ r=phaseCollectiveNormalized (actualGram ψ) r := by
  funext N
  unfold physicalCollectiveNormalized phaseCollectiveNormalized phaseCollectiveValues
  rw [tensorPowerGram]

#print axioms phase_collective_measure
#print axioms phase_physical_collective_upper
#print axioms phase_collective_prefactor_limit
end PurePrefactor
end

