module
public import Derivative
public import TargetPoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.GCongr

@[expose] public section
open scoped BigOperators Matrix
open Polynomial
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

abbrev S3 := Fin 3 → ℝ
abbrev S4 := A38.Phase 3

def state3 (E u w:ℝ) : S3 := ![E,u,w]
def phase (x:S3) : S4 := ![x 0-x 2,-x 1,x 2,x 1]
def decode (p:S4) : S3 := ![p 0+p 2,p 3,p 2]

theorem phase_decode (p:S4) (h:p 1+p 3=0) : phase (decode p)=p := by
  funext i
  fin_cases i <;> simp [phase,decode] <;> linarith

@[simp] theorem decode_phase (x:S3) : decode (phase x)=x := by
  funext i
  fin_cases i <;> simp [phase,decode]

@[simp] theorem phase_zero : phase (0:S3)=0 := by
  funext i;fin_cases i <;> simp [phase]

def g3 (E u w:ℝ) : ℝ :=
  Real.sin u*(1+Real.cos u)*Real.cos (E-w)*(1+Real.cos w)/4

def g2 (E u w:ℝ) : ℝ :=
  (Real.sin u^2*(1+Real.cos w)*Real.sin (E-w)+
    (1+Real.cos u)*Real.sin w*Real.cos (E-w))/2

def rawCoeff (x:S3) : S4 :=
  ![Real.sin (x 0)-g2 (x 0) (x 1) (x 2),
    -g3 (x 0) (x 1) (x 2),g2 (x 0) (x 1) (x 2),g3 (x 0) (x 1) (x 2)]

def actualCoeff (p:S4) : S4 := A38.coeffMap 3 ((1/2:ℝ) • p)

private def wc (t s:ℝ) (v:A38.Coord) : A38.Coord :=
  ⟨t*v.a-s*v.c,v.b,s*v.a+t*v.c⟩
private def zc (C S:ℝ) (v:A38.Coord) : A38.Coord :=
  ⟨C*v.a-S*v.b,S*v.a+C*v.b,v.c⟩

private theorem cubic_algebra (a b t s C S D T:ℝ)
    (hs:s^2+t^2=1) (hu:S^2+C^2=1) :
    (zc C S (wc t s (zc D T (wc t s (zc C (-S) (wc t s ⟨a,b,0⟩)))))).b =
      D*b+T*a+(S^2*(1+D)*b+(1+C)*T*a)*(t^2-1)+
          S*(1+C)*a*(1+D)*(t^3-t) := by
  simp only [wc,zc]
  linear_combination
    (-(C*S*a*t+C*T*a+D*S*a*t+S^2*b+S*a*t))*hs+
      (D*b+T*a*t^2)*hu

theorem twice_phase_0 (x:S3) :
    2*A38.extend ((1/2:ℝ) • phase x) 0=x 0-x 2 := by
  norm_num [A38.extend,phase,Pi.smul_apply,smul_eq_mul] <;> ring
theorem twice_phase_1 (x:S3) :
    2*A38.extend ((1/2:ℝ) • phase x) 1= -(x 1) := by
  norm_num [A38.extend,phase,Pi.smul_apply,smul_eq_mul] <;> ring
theorem twice_phase_2 (x:S3) :
    2*A38.extend ((1/2:ℝ) • phase x) 2=x 2 := by
  norm_num [A38.extend,phase,Pi.smul_apply,smul_eq_mul] <;> ring
theorem twice_phase_3 (x:S3) :
    2*A38.extend ((1/2:ℝ) • phase x) 3=x 1 := by
  norm_num [A38.extend,phase,Pi.smul_apply,smul_eq_mul] <;> ring

theorem actual_response_cubic (x:S3) (θ:ℝ) :
    A38.response 3 θ (A38.extend ((1/2:ℝ) • phase x)) =
      Real.sin (x 0)+2*g2 (x 0) (x 1) (x 2)*(Real.cos (2*θ)^2-1)+
      4*g3 (x 0) (x 1) (x 2)*(Real.cos (2*θ)^3-Real.cos (2*θ)) := by
  rw [A38.response_state]
  simp only [A38.state,A38.pushW,A38.pushZ,Nat.reduceAdd,twice_phase_0,twice_phase_1,
    twice_phase_2,twice_phase_3,Real.sin_neg,Real.cos_neg]
  have hsin:Real.sin (x 0)=Real.cos (x 2)*Real.sin (x 0-x 2)+
      Real.sin (x 2)*Real.cos (x 0-x 2) := by
    calc
      Real.sin (x 0)=Real.sin ((x 0-x 2)+x 2) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.sin_add]; ring
  rw [hsin]
  unfold g2 g3
  have h:=cubic_algebra (Real.cos (x 0-x 2)) (Real.sin (x 0-x 2))
    (Real.cos (2*θ)) (Real.sin (2*θ)) (Real.cos (x 1)) (Real.sin (x 1))
    (Real.cos (x 2)) (Real.sin (x 2)) (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
  simp only [wc,zc] at h
  linear_combination h

theorem actual_coeff_formula (x:S3) : actualCoeff (phase x)=rawCoeff x := by
  apply A38.synth_injective
  intro θ
  rw [actualCoeff,A38.coeffMap_response,actual_response_cubic]
  have h4:Real.cos (4*θ)=2*Real.cos (2*θ)^2-1 := by
    rw [show 4*θ=2*(2*θ) by ring,Real.cos_two_mul]
  have h6:Real.cos (6*θ)=4*Real.cos (2*θ)^3-3*Real.cos (2*θ) := by
    rw [show 6*θ=3*(2*θ) by ring,Real.cos_three_mul]
  norm_num [A38.synth,rawCoeff,Fin.sum_univ_succ,Matrix.cons_val,Real.cos_zero]
  rw [h4,h6]
  ring

def root (α:ℝ) : S3 := state3 (3*α) (2*α) (2*α)
def target (α:ℝ) : S4 := actualCoeff (phase (root α))
def A (α:ℝ) : ℝ := Real.sin (3*α)
def b (α:ℝ) : ℝ := g3 (3*α) (2*α) (2*α)
def d (α:ℝ) : ℝ := g2 (3*α) (2*α) (2*α)

theorem target_formula (α:ℝ) : target α= ![A α-d α,-b α,d α,b α] := by
  simp [target,actual_coeff_formula,rawCoeff,root,state3,A,b,d]

theorem cos_double (α:ℝ) : Real.cos (2*α)=2*Real.cos α^2-1 := by
  rw [Real.cos_two_mul]

theorem b_formula (α:ℝ) : b α=2*Real.sin α*Real.cos α^6 := by
  unfold b g3
  rw [show 3*α-2*α=α by ring,Real.sin_two_mul,cos_double]
  ring

theorem d_formula (α:ℝ) : d α=2*(Real.sin α*Real.cos α^6+
      3*Real.sin α^3*Real.cos α^4) := by
  unfold d g2
  rw [show 3*α-2*α=α by ring,Real.sin_two_mul,cos_double]
  linear_combination (-2*Real.sin α*Real.cos α^4)*(Real.sin_sq_add_cos_sq α)

def step (α:ℝ) (x:S3) : S3 :=
  ![x 0+A α-Real.sin (x 0),x 1+b α-g3 (x 0) (x 1) (x 2),
    x 2+d α-g2 (x 0) (x 1) (x 2)]

def actualStep (α:ℝ) (p:S4) : S4 := p+target α-actualCoeff p

theorem step_bridge (α:ℝ) (x:S3) :
    actualStep α (phase x)=phase (step α x) := by
  unfold actualStep
  rw [actual_coeff_formula,target_formula]
  funext i
  fin_cases i <;> simp [phase,step,rawCoeff] <;> ring

@[simp] theorem step_root (α:ℝ) : step α (root α)=root α := by
  funext i
  fin_cases i <;> simp [step,root,state3,A,b,d]

def orbit (α:ℝ) : ℕ → S3
  | 0=>0
  | n+1=>step α (orbit α n)
def actualOrbit (α:ℝ) : ℕ → S4
  | 0=>0
  | n+1=>actualStep α (actualOrbit α n)

theorem orbit_bridge (α:ℝ) (n:ℕ) : actualOrbit α n=phase (orbit α n) := by
  induction n with
  | zero=>simp [actualOrbit,orbit]
  | succ n ih=>simp only [actualOrbit,orbit,ih,step_bridge]

theorem g3_abs_le_sin (E u w:ℝ) : |g3 E u w|≤|Real.sin u| := by
  unfold g3
  rw [abs_div,abs_of_pos (by norm_num:0<(4:ℝ)),div_le_iff₀ (by norm_num:0<(4:ℝ))]
  simp only [abs_mul]
  have h1:|1+Real.cos u|≤2:=by
    rw [abs_le];constructor <;> linarith [Real.neg_one_le_cos u,Real.cos_le_one u]
  have h2:|1+Real.cos w|≤2:=by
    rw [abs_le];constructor <;> linarith [Real.neg_one_le_cos w,Real.cos_le_one w]
  calc
    _ ≤ |Real.sin u| * 2*1*2 := by gcongr <;> exact Real.abs_cos_le_one _
    _ = _ := by ring

theorem top_barrier (α:ℝ) (x:S3) (h:x 1≥2*Real.pi) (_hb:0<b α) :
    (step α x) 1≥2*Real.pi+b α := by
  have hs:|Real.sin (x 1)|≤x 1-2*Real.pi := by
    have hh:=Real.abs_sin_sub_sin_le (x 1) (2*Real.pi)
    rw [Real.sin_two_pi,sub_zero,abs_of_nonneg (sub_nonneg.mpr h)] at hh
    exact hh
  have hg: g3 (x 0) (x 1) (x 2)≤x 1-2*Real.pi :=
    (le_abs_self _).trans ((g3_abs_le_sin _ _ _).trans hs)
  change x 1+b α-g3 (x 0) (x 1) (x 2)≥2*Real.pi+b α
  linarith

#print axioms actual_coeff_formula
#print axioms orbit_bridge
#print axioms top_barrier
end
end A38FPI
