module
public import QuantumGate
public import RevBitSwap
public import Mathlib.Tactic.Ring
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
namespace QuantumPrimitive
noncomputable section

open QuantumGate

def xMatrix (i j : Bool) : ℂ := if i = !j then 1 else 0

def sgn (b : Bool) : ℂ := if b then -1 else 1

def rt : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem rt_sq : rt * rt = 1 / 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  unfold rt
  push_cast
  have hh : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast h
  have hnn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  linear_combination -hh

def had (i j : Bool) : ℂ := rt * if i && j then -1 else 1

def omega : ℂ := rt * (1 + Complex.I)
def omegaBar : ℂ := rt * (1 - Complex.I)

theorem omega_mul_bar : omega * omegaBar = 1 := by
  unfold omega omegaBar
  calc
    _ = rt * rt * (1 - Complex.I ^ 2) := by ring
    _ = 1 := by rw [rt_sq, Complex.I_sq]; norm_num

theorem omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  calc
    _ = rt * rt * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
    _ = Complex.I := by rw [rt_sq,Complex.I_sq]; ring

theorem omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2*2 by decide, pow_mul,omega_sq,Complex.I_sq]

@[simp] theorem star_rt : star rt = rt := by simp [rt]
@[simp] theorem conj_rt : (starRingEnd ℂ) rt = rt := star_rt
@[simp] theorem star_omega : star omega = omegaBar := by
  simp [omega,omegaBar,sub_eq_add_neg,Complex.star_def]
@[simp] theorem star_omegaBar : star omegaBar = omega := by
  simp [omega,omegaBar,sub_eq_add_neg,Complex.star_def]

def phase (z : ℂ) (i j : Bool) : ℂ := if i=j then if i then z else 1 else 0

def phaseGate (i : W) (z : ℂ) : Gate W := .one i (phase z)

theorem phase_valid (i : W) (z : ℂ) (hz : star z * z = 1) : (phaseGate i z).valid := by
  have hh : (starRingEnd ℂ) z * z = 1 := hz
  intro a b; cases a <;> cases b <;> simp [phaseGate,Gate.valid,phase,Fintype.sum_bool,hh]

theorem x_valid (i : W) : (Gate.one i xMatrix).valid := by
  intro a b; cases a <;> cases b <;> simp [Gate.valid,xMatrix,Fintype.sum_bool]

theorem had_valid (i : W) : (Gate.one i had).valid := by
  intro a b
  cases a <;> cases b <;> simp [Gate.valid,had,Fintype.sum_bool,rt_sq]
  all_goals ring

theorem phase_eval [DecidableEq W] (i : W) (z : ℂ) (p : State W) (x : W → Bool) :
    (phaseGate i z).eval p x = (if x i then z else 1) * p x := by
  cases h:x i
  · have hh : Function.update x i false = x := by rw [←h,Function.update_eq_self]
    simp [phaseGate,Gate.eval,phase,Fintype.sum_bool,h,hh]
  · have hh : Function.update x i true = x := by rw [←h,Function.update_eq_self]
    simp [phaseGate,Gate.eval,phase,Fintype.sum_bool,h,hh]

theorem x_eval [DecidableEq W] (i : W) (p : State W) (x : W → Bool) :
    (Gate.one i xMatrix).eval p x = p (Function.update x i (!x i)) := by
  cases h:x i <;> simp [Gate.eval,xMatrix,Fintype.sum_bool,h]

theorem cx_eval [DecidableEq W] (c t : W) (p : State W) (x : W → Bool) :
    (Gate.cx c t).eval p x = p (Function.update x t (x t ^^ x c)) := rfl

def ccz (a b c : W) : List (Gate W) :=
  [phaseGate a omega, phaseGate b omega, phaseGate c omega,
   .cx a b, phaseGate b omegaBar, .cx a b,
   .cx a c, phaseGate c omegaBar, .cx b c, phaseGate c omega,
   .cx a c, phaseGate c omegaBar, .cx b c]

theorem ccz_cost (a b c : W) : QuantumGate.cost (ccz a b c) = 6 := rfl

theorem ccz_valid (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ g ∈ ccz a b c, g.valid := by
  have ho : star omega * omega = 1 := by rw [star_omega,mul_comm,omega_mul_bar]
  have hb : star omegaBar * omegaBar = 1 := by rw [star_omegaBar,omega_mul_bar]
  intro g hg
  simp only [ccz,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact phase_valid _ _ ho | exact phase_valid _ _ hb | exact hab | exact hac | exact hbc

theorem phase_parity (a b c : Bool) :
    (if b ^^ c then omegaBar else 1) *
    ((if a ^^ b ^^ c then omega else 1) *
    ((if a ^^ c then omegaBar else 1) *
    ((if a ^^ b then omegaBar else 1) *
    ((if c then omega else 1) * ((if b then omega else 1) * (if a then omega else 1)))))) =
    if a && b && c then -1 else 1 := by
  cases a <;> cases b <;> cases c <;> simp
  all_goals first | rw [← omega_four]; ring |
    calc
      _ = (omega * omegaBar)^2 := by ring
      _ = 1 := by rw [omega_mul_bar]; norm_num

theorem ccz_eval [DecidableEq W] (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : State W) (x : W → Bool) :
    eval (ccz a b c) p x = sgn (x a && x b && x c) * p x := by
  simp only [ccz,eval,phase_eval,cx_eval]
  cases ha:x a <;> cases hb:x b <;> cases hc:x c <;>
    simp [Function.update,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,ha,hb,hc,sgn]
  all_goals
    have hh := congrArg₂ (fun v w => Function.update (Function.update x c v) b w) hc hb
    simp only [Function.update_eq_self] at hh
    rw [←hh]
  case true.true.true =>
    calc
      _ = omega^4 * p x := by ring
      _ = _ := by rw [omega_four]; ring
  all_goals first | rfl |
    calc
      _ = (omega * omegaBar)^2 * p x := by ring
      _ = _ := by rw [omega_mul_bar]; norm_num


def ccx (a b c : W) : List (Gate W) := [.one c had] ++ ccz a b c ++ [.one c had]

theorem ccx_cost (a b c : W) : QuantumGate.cost (ccx a b c) = 6 := by
  simp only [ccx,QuantumGate.cost_append,ccz_cost]
  rfl

theorem ccx_valid (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ g ∈ ccx a b c, g.valid := by
  intro g hg
  simp only [ccx,List.mem_append,List.mem_singleton] at hg
  rcases hg with (rfl|h)|rfl
  · exact had_valid c
  · exact ccz_valid a b c hab hac hbc g h
  · exact had_valid c

theorem ccx_eval [DecidableEq W] (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : State W) (x : W → Bool) :
    eval (ccx a b c) p x = p (Function.update x c (x c ^^ (x a && x b))) := by
  simp only [ccx,eval_append]
  simp only [eval,Gate.eval,Fintype.sum_bool,ccz_eval a b c hab hac hbc]
  cases ha:x a <;> cases hb:x b <;> cases hc:x c <;>
    simp [had,sgn,Function.update,hac,hbc,ha,hb,hc]
  all_goals
    ring_nf
    rw [show rt ^ 2 = 1/2 by rw [pow_two,rt_sq]]
    ring

end
end QuantumPrimitive
