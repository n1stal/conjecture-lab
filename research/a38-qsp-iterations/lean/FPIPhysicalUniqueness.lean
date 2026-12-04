module
public import FPIErrorOrbit
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open scoped Matrix Topology
open Polynomial Set Filter
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def phaseRef (α:ℝ) : S4 := (1/2:ℝ) • phase (root α)

def period4 (k:Fin 4→ℤ) : S4 := fun i=>(k i:ℝ)*Real.pi

private theorem coordMat_inj : Function.Injective A38.coordMat := by
  intro v u h
  have ha:=congrArg (fun M:A38.M2=>(M 0 0).re) h
  have hb:=congrArg (fun M:A38.M2=>(M 0 0).im) h
  have hc:=congrArg (fun M:A38.M2=>(M 0 1).im) h
  simp [A38.coordMat,Complex.mul_re,Complex.mul_im] at ha hb hc
  rcases v with ⟨a,b,c⟩
  rcases u with ⟨a',b',c'⟩
  simp only at ha hb hc
  cases ha
  cases hb
  cases hc
  rfl

/-- Equality at every real signal point implies equality of the actual
polynomial coordinates, including the sine-weighted X coordinate. -/
theorem poly_eq_of_state (m:ℕ) (φ ψ:ℕ→ℝ)
    (h:∀ θ:ℝ,A38.state m θ φ=A38.state m θ ψ) :
    (A38.pstate m φ).a=(A38.pstate m ψ).a ∧
    (A38.pstate m φ).b=(A38.pstate m ψ).b ∧
    (A38.pstate m φ).c=(A38.pstate m ψ).c := by
  let P:=A38.pstate m φ
  let R:=A38.pstate m ψ
  have hEq:∀ t∈Set.Ioo (-1:ℝ) 1, P.a.eval t=R.a.eval t ∧
      P.b.eval t=R.b.eval t ∧ P.c.eval t=R.c.eval t := by
    intro t ht
    let θ:=Real.arccos t/2
    have hc:Real.cos (2*θ)=t:=by
      rw [show 2*θ=Real.arccos t by dsimp [θ];ring]
      exact Real.cos_arccos ht.1.le ht.2.le
    have hs:Real.sin (2*θ)≠0:=by
      intro hz
      have hh:=Real.sin_sq_add_cos_sq (2*θ)
      rw [hz,hc] at hh
      have he:0<(1-t)*(1+t):=mul_pos (by linarith [ht.2]) (by linarith [ht.1])
      nlinarith
    have hh:=h θ
    rw [←A38.pstate_eval m θ φ,←A38.pstate_eval m θ ψ] at hh
    have h1:=congrArg A38.Coord.a hh
    have h2:=congrArg A38.Coord.b hh
    have h3:=congrArg A38.Coord.c hh
    change P.a.eval (Real.cos (2*θ))=R.a.eval (Real.cos (2*θ)) at h1
    change P.b.eval (Real.cos (2*θ))=R.b.eval (Real.cos (2*θ)) at h2
    change Real.sin (2*θ)*P.c.eval (Real.cos (2*θ))=
      Real.sin (2*θ)*R.c.eval (Real.cos (2*θ)) at h3
    rw [hc] at h1 h2 h3
    exact ⟨h1,h2,mul_left_cancel₀ hs h3⟩
  have hi: (Set.Ioo (-1:ℝ) 1).Infinite:=Set.Ioo_infinite (by norm_num)
  refine ⟨?_,?_,?_⟩
  · exact Polynomial.eq_of_infinite_eval_eq P.a R.a (hi.mono fun t ht=>(hEq t ht).1)
  · exact Polynomial.eq_of_infinite_eval_eq P.b R.b (hi.mono fun t ht=>(hEq t ht).2.1)
  · exact Polynomial.eq_of_infinite_eval_eq P.c R.c (hi.mono fun t ht=>(hEq t ht).2.2)

def leadC (m:ℕ) (φ:ℕ→ℝ) : ℝ := (A38.pstate (m+1) φ).c.coeff m

/-- Recover both sine and cosine of the last doubled phase from the two
top polynomial coefficients and the common leading X coefficient. -/
theorem leadAB (m:ℕ) (φ:ℕ→ℝ) :
    (A38.pstate (m+1) φ).a.coeff (m+1)=
      Real.cos (2*φ (m+1))*leadC m φ ∧
    (A38.pstate (m+1) φ).b.coeff (m+1)=
      Real.sin (2*φ (m+1))*leadC m φ := by
  let v:=A38.pstate m φ
  have hdeg:=A38.poly_degree m φ
  have hc:v.c.coeff (m+1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by
    change (A38.pstate m φ).c.natDegree<m+1
    omega)
  have hb:v.b.coeff (m+1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by
    change (A38.pstate m φ).b.natDegree<m+1
    omega)
  have hw:(A38.pW v).a=X*(A38.pW v).c-v.c:=by simp [A38.pW];ring
  have hW:(A38.pW v).a.coeff (m+1)=leadC m φ:=by
    rw [hw,Polynomial.coeff_sub,Polynomial.coeff_X_mul,hc,sub_zero]
    rfl
  have hb':(A38.pW v).b.coeff (m+1)=0:=hb
  constructor
  · change (C (Real.cos (2*φ (m+1)))*(A38.pW v).a-
        C (Real.sin (2*φ (m+1)))*(A38.pW v).b).coeff (m+1)=_
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,hW,hb']
    ring
  · change (C (Real.sin (2*φ (m+1)))*(A38.pW v).a+
        C (Real.cos (2*φ (m+1)))*(A38.pW v).b).coeff (m+1)=_
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,hW,hb']
    ring

theorem leadC_zero (φ:ℕ→ℝ) : leadC 0 φ=Real.cos (2*φ 0) := by
  simp [leadC,A38.pstate,A38.pZ,A38.pW]

theorem leadC_succ (m:ℕ) (φ:ℕ→ℝ) :
    leadC (m+1) φ=(1+Real.cos (2*φ (m+1)))*leadC m φ := by
  change ((A38.pstate (m+1) φ).a+X*(A38.pstate (m+1) φ).c).coeff (m+1)=_
  rw [Polynomial.coeff_add,Polynomial.coeff_X_mul,(leadAB m φ).1]
  change Real.cos (2*φ (m+1))*leadC m φ+leadC m φ=_
  ring

private theorem pushW_left_inverse (θ:ℝ) (v:A38.Coord) :
    A38.pushW (-θ) (A38.pushW θ v)=v := by
  rcases v with ⟨a,b,c⟩
  simp only [A38.pushW,mul_neg,Real.cos_neg,Real.sin_neg,A38.Coord.mk.injEq]
  refine ⟨?_,True.intro,?_⟩
  · linear_combination a*(Real.sin_sq_add_cos_sq (2*θ))
  · linear_combination c*(Real.sin_sq_add_cos_sq (2*θ))

private theorem pushZ_left_inverse (θ:ℝ) (v:A38.Coord) :
    A38.pushZ (-θ) (A38.pushZ θ v)=v := by
  rcases v with ⟨a,b,c⟩
  simp only [A38.pushZ,mul_neg,Real.cos_neg,Real.sin_neg,A38.Coord.mk.injEq]
  refine ⟨?_,?_,True.intro⟩
  · linear_combination a*(Real.sin_sq_add_cos_sq (2*θ))
  · linear_combination b*(Real.sin_sq_add_cos_sq (2*θ))

private theorem state_peel (m:ℕ) (φ ψ:ℕ→ℝ)
    (hc:Real.cos (2*φ (m+1))=Real.cos (2*ψ (m+1)))
    (hs:Real.sin (2*φ (m+1))=Real.sin (2*ψ (m+1)))
    (h:∀ θ:ℝ,A38.state (m+1) θ φ=A38.state (m+1) θ ψ) :
    ∀ θ:ℝ,A38.state m θ φ=A38.state m θ ψ := by
  intro θ
  have he:=h θ
  have hz: A38.pushZ (φ (m+1))=A38.pushZ (ψ (m+1)):=by
    funext v
    simp only [A38.pushZ,hc,hs]
  rw [A38.state,A38.state,hz] at he
  have h1:=congrArg (A38.pushZ (-ψ (m+1))) he
  simp only [pushZ_left_inverse] at h1
  have h2:=congrArg (A38.pushW (-θ)) h1
  simpa only [pushW_left_inverse] using h2

private theorem angle_period (x y:ℝ) (hc:Real.cos x=Real.cos y)
    (hs:Real.sin x=Real.sin y) : ∃ k:ℤ,x=y+(k:ℝ)*(2*Real.pi) := by
  have h:Real.cos (x-y)=1:=by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq y]
  obtain ⟨k,hk⟩:=(Real.cos_eq_one_iff (x-y)).mp h
  exact ⟨k,by linarith⟩

/-- Exact phase peeling theorem. Nonzero leading coefficients along the
specified reference guarantee there are no other physical representatives
than the genuine periodic lifts. -/
theorem unique_phases (m:ℕ) (φ ψ:ℕ→ℝ)
    (h:∀ θ:ℝ,A38.state m θ φ=A38.state m θ ψ)
    (hLead:∀ j<m,leadC j ψ≠0) :
    ∀ j≤m,∃ k:ℤ,2*φ j=2*ψ j+(k:ℝ)*(2*Real.pi) := by
  induction m with
  | zero=>
    intro j hj
    have hj0:j=0:=by omega
    subst j
    have h0:=h 0
    have ha:=congrArg A38.Coord.a h0
    have hb:=congrArg A38.Coord.b h0
    exact angle_period _ _ ha hb
  | succ m ih=>
    obtain ⟨ha,hb,hc⟩:=poly_eq_of_state (m+1) φ ψ h
    have hlead:leadC m φ=leadC m ψ:=congrArg (fun P:ℝ[X]=>P.coeff m) hc
    have hA:=congrArg (fun P:ℝ[X]=>P.coeff (m+1)) ha
    have hB:=congrArg (fun P:ℝ[X]=>P.coeff (m+1)) hb
    rw [(leadAB m φ).1,(leadAB m ψ).1,hlead] at hA
    rw [(leadAB m φ).2,(leadAB m ψ).2,hlead] at hB
    have hn:=hLead m (by omega)
    have hcos:=mul_right_cancel₀ hn hA
    have hsin:=mul_right_cancel₀ hn hB
    intro j hj
    by_cases he:j=m+1
    · subst j
      exact angle_period _ _ hcos hsin
    · exact ih (state_peel m φ ψ hcos hsin h) (fun j hj=>hLead j (by omega))
        j (by omega)

theorem phaseRef_leads (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    ∀ j<3,leadC j (A38.extend (phaseRef α))≠0 := by
  let ψ:=A38.extend (phaseRef α)
  have hC:=path_cos_pos α h0 hα
  have hV:0<Real.cos (2*α):=by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have h0':2*ψ 0=α:=by
    change 2*A38.extend ((1/2:ℝ) • phase (root α)) 0=α
    rw [twice_phase_0]
    simp [root,state3] <;> ring
  have h1:2*ψ 1= -(2*α):=by
    change 2*A38.extend ((1/2:ℝ) • phase (root α)) 1=_
    rw [twice_phase_1];rfl
  have h2:2*ψ 2=2*α:=by
    change 2*A38.extend ((1/2:ℝ) • phase (root α)) 2=_
    rw [twice_phase_2];rfl
  have hL0:0<leadC 0 ψ:=by rw [leadC_zero,h0'];exact hC
  have hL1:0<leadC 1 ψ:=by
    rw [leadC_succ,h1,Real.cos_neg]
    exact mul_pos (by positivity) hL0
  have hL2:0<leadC 2 ψ:=by
    rw [leadC_succ,h2]
    exact mul_pos (by positivity) hL1
  intro j hj
  interval_cases j
  · exact hL0.ne'
  · exact hL1.ne'
  · exact hL2.ne'

theorem maximal_physical_only_lifts (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6)
    (p:S4) (h:∀ θ:ℝ,A38.qsp 3 θ (A38.extend p)=
      A38.qsp 3 θ (A38.extend (phaseRef α))) :
    ∃ k:Fin 4→ℤ,p=phaseRef α+period4 k := by
  have hs:∀ θ:ℝ,A38.state 3 θ (A38.extend p)=
      A38.state 3 θ (A38.extend (phaseRef α)):=by
    intro θ
    apply coordMat_inj
    simpa only [A38.state_physical] using h θ
  have hp:=unique_phases 3 _ _ hs (phaseRef_leads α h0 hα)
  have hh:∀ i:Fin 4,∃ k:ℤ,2*p i=2*phaseRef α i+(k:ℝ)*(2*Real.pi):=by
    intro i
    simpa only [A38.extend_val] using hp i.val (by omega)
  choose k hk using hh
  refine ⟨k,?_⟩
  funext i
  simp only [Pi.add_apply,period4]
  linarith [hk i]

#print axioms maximal_physical_only_lifts
end
end A38FPI
