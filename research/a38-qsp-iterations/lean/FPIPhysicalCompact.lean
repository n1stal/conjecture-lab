module
public import FPIPhysicalUniqueness
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Sequences

@[expose] public section
open scoped Matrix Topology
open Set Filter
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

/-- Literal source fixed-point iteration in the undoubled reduced phases. -/
def fpi (α:ℝ) : ℕ→S4
  | 0=>0
  | n+1=>fpi α n+(1/2:ℝ) • (target α-A38.coeffMap 3 (fpi α n))

theorem fpi_actual (α:ℝ) (n:ℕ) : (2:ℝ) • fpi α n=actualOrbit α n := by
  induction n with
  | zero=>simp [fpi,actualOrbit]
  | succ n ih=>
    unfold fpi actualOrbit actualStep
    rw [←ih,actualCoeff,smul_smul]
    have hh:(1/2:ℝ)*2=1:=by norm_num
    rw [hh,one_smul,smul_add,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
    abel

theorem decode_fpi (α:ℝ) (n:ℕ) : decode ((2:ℝ) • fpi α n)=orbit α n := by
  rw [fpi_actual,orbit_bridge,decode_phase]

theorem decode_norm (p q:S4) : ‖decode p-decode q‖≤2*‖p-q‖ := by
  have hc:∀ i:Fin 4,|p i-q i|≤‖p-q‖:=by
    intro i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (p-q) i
  apply (pi_norm_le_iff_of_nonneg (by positivity:0≤(2:ℝ)*‖p-q‖)).mpr
  intro i
  fin_cases i
  · change ‖p 0+p 2-(q 0+q 2)‖≤_
    rw [Real.norm_eq_abs]
    rw [show p 0+p 2-(q 0+q 2)=(p 0-q 0)+(p 2-q 2) by ring]
    exact (abs_add_le _ _).trans (by linarith [hc 0,hc 2])
  · change ‖p 3-q 3‖≤_
    rw [Real.norm_eq_abs]
    exact (hc 3).trans (by linarith [norm_nonneg (p-q)])
  · change ‖p 2-q 2‖≤_
    rw [Real.norm_eq_abs]
    exact (hc 2).trans (by linarith [norm_nonneg (p-q)])

theorem decode_lift (α:ℝ) (k:Fin 4→ℤ) :
    decode ((2:ℝ) • (phaseRef α+period4 k))=
      root α+shift (![k 0+k 2,k 3,k 2]:Lattice) := by
  funext i
  fin_cases i <;> simp [decode,phaseRef,phase,root,state3,shift,period4,smul_eq_mul,
    Int.cast_add,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem physical_lift_separation (α ε:ℝ)
    (h:∀ n:ℕ,∀ k:Lattice,ε≤‖orbit α n-(root α+shift k)‖) :
    ∀ n:ℕ,∀ k:Fin 4→ℤ, ε/4≤‖fpi α n-(phaseRef α+period4 k)‖ := by
  intro n k
  have hh:=decode_norm ((2:ℝ) • fpi α n) ((2:ℝ) • (phaseRef α+period4 k))
  rw [decode_fpi,decode_lift,←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ))] at hh
  have he:=h n (![k 0+k 2,k 3,k 2]:Lattice)
  linarith

theorem period4_add (k l:Fin 4→ℤ) : period4 (k+l)=period4 k+period4 l := by
  funext i
  simp [period4,Int.cast_add,add_mul]

private theorem state_congr_phases (m:ℕ) (φ ψ:ℕ→ℝ)
    (hc:∀ j≤m,Real.cos (2*φ j)=Real.cos (2*ψ j))
    (hs:∀ j≤m,Real.sin (2*φ j)=Real.sin (2*ψ j)) (θ:ℝ) :
    A38.state m θ φ=A38.state m θ ψ := by
  induction m with
  | zero=>simp only [A38.state,hc 0 le_rfl,hs 0 le_rfl]
  | succ m ih=>
    have h:=ih (fun j hj=>hc j (by omega)) (fun j hj=>hs j (by omega))
    rw [A38.state,A38.state,h]
    simp only [A38.pushZ,hc (m+1) le_rfl,hs (m+1) le_rfl]

theorem physical_periodic (p:S4) (k:Fin 4→ℤ) (θ:ℝ) :
    A38.qsp 3 θ (A38.extend (p+period4 k))=A38.qsp 3 θ (A38.extend p) := by
  rw [A38.state_physical,A38.state_physical]
  congr 1
  apply state_congr_phases
  · intro j hj
    let i:Fin 4:=⟨j,by omega⟩
    change Real.cos (2*A38.extend (p+period4 k) i.val)=
      Real.cos (2*A38.extend p i.val)
    rw [A38.extend_val,A38.extend_val]
    simp only [Pi.add_apply,period4]
    rw [show 2*(p i+(k i:ℝ)*Real.pi)=2*p i+(k i:ℝ)*(2*Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · intro j hj
    let i:Fin 4:=⟨j,by omega⟩
    change Real.sin (2*A38.extend (p+period4 k) i.val)=
      Real.sin (2*A38.extend p i.val)
    rw [A38.extend_val,A38.extend_val]
    simp only [Pi.add_apply,period4]
    rw [show 2*(p i+(k i:ℝ)*Real.pi)=2*p i+(k i:ℝ)*(2*Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]

private theorem Rz_cont : Continuous A38.Rz := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [A38.Rz] <;> fun_prop

private theorem extend_cont (j:ℕ) : Continuous (fun p:S4=>A38.extend p j) := by
  by_cases h:j<4
  · simp [A38.extend,h]
    exact continuous_apply (⟨j,h⟩:Fin 4)
  · simp [A38.extend,h]
    exact continuous_const

private theorem half_cont (m:ℕ) (θ:ℝ) :
    Continuous (fun p:S4=>A38.half m θ (A38.extend p)) := by
  induction m with
  | zero=>simp only [A38.half];exact continuous_const
  | succ m ih=>
    simp only [A38.half]
    exact ((Rz_cont.comp (extend_cont (m+1))).mul continuous_const).mul ih

theorem physical_cont (θ:ℝ) :
    Continuous (fun p:S4=>A38.qsp 3 θ (A38.extend p)) := by
  have hH:=half_cont 3 θ
  have hT:Continuous (fun p:S4=>(A38.half 3 θ (A38.extend p))ᵀ):=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((continuous_apply j).comp hH)
  unfold A38.qsp
  exact (hH.mul (Rz_cont.comp (continuous_const.mul (extend_cont 0)))).mul hT

def wrapIndex (p:S4) : Fin 4→ℤ := fun i=>⌊p i/Real.pi⌋
def wrap (p:S4) : S4 := p-period4 (wrapIndex p)
def torusBox : Set S4 := {p|∀ i, p i∈Set.Icc (0:ℝ) Real.pi}

theorem wrap_mem (p:S4) : wrap p∈torusBox := by
  intro i
  have h1:=Int.floor_le (p i/Real.pi)
  have h2:=Int.lt_floor_add_one (p i/Real.pi)
  have hp:0<Real.pi:=Real.pi_pos
  have hl:((⌊p i/Real.pi⌋:ℤ):ℝ)*Real.pi≤p i:=(le_div_iff₀ hp).mp h1
  have hu:p i<(((⌊p i/Real.pi⌋:ℤ):ℝ)+1)*Real.pi:=(div_lt_iff₀ hp).mp h2
  change 0≤p i-((⌊p i/Real.pi⌋:ℤ):ℝ)*Real.pi ∧
    p i-((⌊p i/Real.pi⌋:ℤ):ℝ)*Real.pi≤Real.pi
  constructor <;> linarith
theorem torusBox_compact : IsCompact torusBox :=
  isCompact_pi_infinite (fun _=>isCompact_Icc)

theorem physical_wrap (p:S4) (θ:ℝ) :
    A38.qsp 3 θ (A38.extend (wrap p))=A38.qsp 3 θ (A38.extend p) := by
  have h:=physical_periodic (wrap p) (wrapIndex p) θ
  rw [show wrap p+period4 (wrapIndex p)=p by simp [wrap]] at h
  exact h.symm

/-- Separation from the maximal lattice excludes even a pointwise convergent
subsequence of the complete physical QSP matrices. The compact torus
argument does not assume phases themselves converge when matrices converge. -/
theorem no_physical_subsequence (α δ:ℝ) (h0:0≤α) (hα:α<Real.pi/6) (hδ:0<δ)
    (hSep:∀ n:ℕ,∀ k:Fin 4→ℤ,δ≤‖fpi α n-(phaseRef α+period4 k)‖) :
    ∀ s:ℕ→ℕ, ¬(∀ θ:ℝ,Tendsto
      (fun n=>A38.qsp 3 θ (A38.extend (fpi α (s n)))) atTop
      (𝓝 (A38.qsp 3 θ (A38.extend (phaseRef α))))) := by
  intro s h
  let x:ℕ→S4:=fun n=>wrap (fpi α (s n))
  obtain ⟨p,hp,j,hj,hlim⟩:=torusBox_compact.tendsto_subseq (fun n=>wrap_mem (fpi α (s n)))
  have hEq:∀ θ:ℝ,A38.qsp 3 θ (A38.extend p)=A38.qsp 3 θ (A38.extend (phaseRef α)):=by
    intro θ
    have h1: Tendsto (fun n=>A38.qsp 3 θ (A38.extend (x (j n)))) atTop
        (𝓝 (A38.qsp 3 θ (A38.extend p))) :=
      (physical_cont θ).continuousAt.tendsto.comp hlim
    have h2: Tendsto (fun n=>A38.qsp 3 θ (A38.extend (x (j n)))) atTop
        (𝓝 (A38.qsp 3 θ (A38.extend (phaseRef α)))) :=by
      simpa only [x,physical_wrap,Function.comp_def] using (h θ).comp hj.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  obtain ⟨k,hk⟩:=maximal_physical_only_lifts α h0 hα p hEq
  have hdist:∀ n:ℕ,δ≤‖x (j n)-p‖:=by
    intro n
    rw [hk]
    change δ≤‖fpi α (s (j n))-period4 (wrapIndex (fpi α (s (j n))))-
       (phaseRef α+period4 k)‖
    rw [show fpi α (s (j n))-period4 (wrapIndex (fpi α (s (j n))))-
       (phaseRef α+period4 k)=
       fpi α (s (j n))-(phaseRef α+period4 (wrapIndex (fpi α (s (j n)))+k)) by
          rw [period4_add];abel]
    exact hSep _ _
  have hnorm:Tendsto (fun n=>‖x (j n)-p‖) atTop (𝓝 0) :=by
    have ht:Tendsto (fun n=>x (j n)-p) atTop (𝓝 (p-p)):=
      hlim.sub tendsto_const_nhds
    simpa using ht.norm
  have hle:=ge_of_tendsto' hnorm hdist
  linarith

#print axioms fpi_actual
#print axioms no_physical_subsequence
end
end A38FPI
