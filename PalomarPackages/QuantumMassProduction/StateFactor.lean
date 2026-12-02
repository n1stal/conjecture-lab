module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace StateFactor
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

-- Real nonnegative magnitudes of both children summed in quadrature.
def childMass {n : ℕ} (w : Bits (n + 1) → ℝ) (u : Bits n) : ℝ :=
  Real.sqrt ((w (Fin.cons false u))^2 + (w (Fin.cons true u))^2)

theorem childMass_nonneg {n : ℕ} (w : Bits (n+1) → ℝ) (u : Bits n) :
    0 ≤ childMass w u := Real.sqrt_nonneg _

theorem childMass_sq {n : ℕ} (w : Bits (n+1) → ℝ) (u : Bits n) :
    childMass w u ^ 2 = (w (Fin.cons false u))^2 + (w (Fin.cons true u))^2 := by
  exact Real.sq_sqrt (by positivity)

def rotCoeff {n : ℕ} (w : Bits (n+1) → ℝ) (u : Bits n) (b : Bool) : ℝ :=
  if childMass w u = 0 then if b then 0 else 1
  else w (Fin.cons b u) / childMass w u

theorem rotCoeff_sq {n : ℕ} (w : Bits (n+1) → ℝ) (u : Bits n) :
    rotCoeff w u false ^ 2 + rotCoeff w u true ^ 2 = 1 := by
  by_cases h : childMass w u = 0
  · simp [rotCoeff, h]
  · rw [rotCoeff, rotCoeff, ite_eq_right h, ite_eq_right h]
    rw [div_pow, div_pow, ← add_div, ← childMass_sq]
    exact div_self (pow_ne_zero _ h)

theorem childMass_mul_rotCoeff {n : ℕ} (w : Bits (n+1) → ℝ) (u : Bits n) (b : Bool) :
    childMass w u * rotCoeff w u b = w (Fin.cons b u) := by
  by_cases h : childMass w u = 0
  · have hh := childMass_sq w u
    rw [h] at hh
    have hh0 : w (Fin.cons false u) = 0 := by nlinarith [sq_nonneg (w (Fin.cons true u))]
    have hh1 : w (Fin.cons true u) = 0 := by nlinarith [sq_nonneg (w (Fin.cons false u))]
    cases b <;> simp [h, hh0, hh1]
  · rw [rotCoeff, ite_eq_right h]
    field_simp

-- A fixed-basis diagonalization of the normalized real rotation, given explicitly.
theorem diag_norm {a b : ℝ} (h : a^2 + b^2 = 1) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = 1 := by
  rw [Complex.normSq_apply]
  simp
  nlinarith

end
end StateFactor

namespace StateFactor
noncomputable section
abbrev State (n : ℕ) := Bits n → ℂ

def zeroState (n : ℕ) : State n :=
  fun x => if x = fun _ => false then 1 else 0

inductive Op (n : ℕ)
  | diag (f : Bits n → ℂ)
  | one (i : Fin n) (U : Bool → Bool → ℂ)

def Op.eval {n : ℕ} (op : Op n) (ψ : State n) : State n :=
  match op with
  | .diag f => fun x => f x * ψ x
  | .one i U => fun x => ∑ b : Bool, U (x i) b * ψ (Function.update x i b)

def eval {n : ℕ} : List (Op n) → State n → State n
  | [], ψ => ψ
  | op :: ops, ψ => eval ops (op.eval ψ)

def Op.liftTail {n : ℕ} : Op n → Op (n+1)
  | .diag f => .diag (fun x => f (Fin.tail x))
  | .one i U => .one i.succ U

theorem tail_update {n : ℕ} (x : Bits (n+1)) (i : Fin n) (b : Bool) :
    Fin.tail (Function.update x i.succ b) = Function.update (Fin.tail x) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Fin.tail]
  · have hh : j.succ ≠ i.succ := fun e => h (Fin.succ_injective _ e)
    simp [Fin.tail, Function.update, h, hh]

theorem eval_liftTail {n : ℕ} (op : Op n) (ψ : State (n+1)) (b : Bool) (u : Bits n) :
    op.liftTail.eval ψ (Fin.cons b u) = op.eval (fun v => ψ (Fin.cons b v)) u := by
  cases op with
  | diag f => simp [Op.liftTail, Op.eval]
  | one i U =>
    simp only [Op.liftTail, Op.eval, Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro c hc
    congr 1
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Function.update, Ne.symm (Fin.succ_ne_zero i)]
    · by_cases h : k = i
      · subst k
        simp
      · have hh : k.succ ≠ i.succ := fun e => h (Fin.succ_injective _ e)
        simp [Function.update, h, hh]

theorem eval_append {n : ℕ} (l r : List (Op n)) (s : State n) :
    eval (l ++ r) s = eval r (eval l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons op xs ih => simp [eval, ih]

theorem eval_map_liftTail {n : ℕ} (ops : List (Op n)) (ψ : State (n+1)) (b : Bool) (u : Bits n) :
    eval (ops.map Op.liftTail) ψ (Fin.cons b u) = eval ops (fun v => ψ (Fin.cons b v)) u := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, eval]
    rw [ih]
    have h : (fun v => op.liftTail.eval ψ (Fin.cons b v)) = op.eval (fun v => ψ (Fin.cons b v)) := by
      funext v
      exact eval_liftTail op ψ b v
    rw [h]

end
end StateFactor
namespace StateFactor
noncomputable section

def Op.valid {n : ℕ} : Op n → Prop
  | .diag f => ∀ x, Complex.normSq (f x) = 1
  | .one _ U => ∀ a b, (∑ c : Bool, star (U c a) * U c b) = if a = b then 1 else 0

def Op.nDiag {n : ℕ} : Op n → ℕ
  | .diag _ => 1
  | .one _ _ => 0

def scale : ℂ := (Real.sqrt 2 : ℝ)

theorem scale_sq : scale ^ 2 = 2 := by
  unfold scale
  norm_cast
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem scale_ne : scale ≠ 0 := by
  intro h
  have hh := scale_sq
  rw [h] at hh
  norm_num at hh

def Q (a b : Bool) : ℂ :=
  if a then (if b then Complex.I else -Complex.I) / scale else 1 / scale

def Qadj (a b : Bool) : ℂ := star (Q b a)

@[simp] theorem star_scale : star scale = scale := by simp [scale]
@[simp] theorem conj_scale : (starRingEnd ℂ) scale = scale := star_scale

theorem Qvalid : ∀ a b : Bool, (∑ c : Bool, star (Q c a) * Q c b) = if a = b then 1 else 0 := by
  intro a b
  cases a <;> cases b <;> simp [Q, Fintype.sum_bool, map_div₀, star_scale, Complex.star_def]
  all_goals
    have h := scale_sq
    field_simp [scale_ne]
    simp [← pow_two, h, Complex.I_sq]
    all_goals norm_num

theorem Qadjvalid : ∀ a b : Bool, (∑ c : Bool, star (Qadj c a) * Qadj c b) = if a = b then 1 else 0 := by
  intro a b
  cases a <;> cases b <;> simp [Qadj, Q, Fintype.sum_bool, map_div₀, star_scale, Complex.star_def]
  all_goals
    have h := scale_sq
    field_simp [scale_ne]
    simp [← pow_two, h, Complex.I_sq]
    all_goals norm_num

theorem update_head {n : ℕ} (b c : Bool) (u : Bits n) :
    Function.update (Fin.cons b u : Bits (n+1)) 0 c = (Fin.cons c u : Bits (n+1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp [Function.update, Fin.succ_ne_zero]

def phaseCoeffs {n : ℕ} (w : Bits (n+1) → ℝ) (x : Bits (n+1)) : ℂ :=
  (rotCoeff w (Fin.tail x) false : ℂ) +
   (if x 0 then -(rotCoeff w (Fin.tail x) true : ℂ) else rotCoeff w (Fin.tail x) true) * Complex.I

theorem phaseCoeffs_valid {n : ℕ} (w : Bits (n+1) → ℝ) (x : Bits (n+1)) :
    Complex.normSq (phaseCoeffs w x) = 1 := by
  have h := rotCoeff_sq w (Fin.tail x)
  cases e : x 0 <;> simp [phaseCoeffs, e, Complex.normSq_apply] <;> nlinarith

theorem head_rotation {n : ℕ} (w : Bits (n+1) → ℝ) (ψ : State (n+1))
    (h : ∀ u, ψ (Fin.cons false u) = childMass w u)
    (h0 : ∀ u, ψ (Fin.cons true u) = 0) :
    eval [.one 0 Qadj, .diag (phaseCoeffs w), .one 0 Q] ψ = fun x => (w x : ℂ) := by
  funext x
  rw [← Fin.cons_self_tail x]
  have r := childMass_mul_rotCoeff w (Fin.tail x) (x 0)
  have rc := congrArg (fun z : ℝ => (z : ℂ)) r
  have hs := scale_sq
  cases e : x 0 <;>
    simp [eval, Op.eval, Fintype.sum_bool, update_head, Qadj, Q, phaseCoeffs, e, h, h0, map_div₀, star_scale, Complex.star_def] at *
  all_goals
    field_simp [scale_ne]
    rw [hs]
  · linear_combination 2 * rc
  · linear_combination 2 * rc - 2 * (childMass w (Fin.tail x) : ℂ) * (rotCoeff w (Fin.tail x) true : ℂ) * Complex.I_sq

end
end StateFactor
namespace StateFactor
noncomputable section

def normalizedReal {n : ℕ} (w : Bits n → ℝ) : Prop := ∑ x, w x ^ 2 = 1

def splitBits (n : ℕ) : Bits (n+1) ≃ Bits n × Bool where
  toFun x := (Fin.tail x, x 0)
  invFun p := Fin.cons p.2 p.1
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp

theorem childMass_normalized {n : ℕ} (w : Bits (n+1) → ℝ)
    (h : normalizedReal w) : normalizedReal (childMass w) := by
  unfold normalizedReal at *
  simp_rw [childMass_sq]
  have e : (∑ x : Bits (n+1), w x ^ 2) =
      ∑ p : Bits n × Bool, w ((splitBits n).symm p) ^ 2 := by
    apply Fintype.sum_equiv (splitBits n)
    intro x
    simp
  rw [e, Fintype.sum_prod_type] at h
  simpa [splitBits, Fintype.sum_bool, add_comm] using h

theorem eval_zero {n : ℕ} (ops : List (Op n)) :
    eval ops (fun _ => 0) = fun _ => 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have e : op.eval (fun _ => 0) = fun _ => 0 := by
      cases op <;> ext x <;> simp [Op.eval]
    simp [eval, e, ih]

theorem zeroState_cons_false {n : ℕ} (u : Bits n) :
    zeroState (n+1) (Fin.cons false u) = zeroState n u := by
  unfold zeroState
  have h : (Fin.cons false u : Bits (n+1)) = (fun _ => false) ↔ u = fun _ => false := by
    constructor
    · intro e
      funext i
      simpa using congrFun e i.succ
    · intro e
      subst u
      funext x
      refine Fin.cases ?_ (fun i => ?_) x <;> simp
  simp [h]

theorem zeroState_cons_true {n : ℕ} (u : Bits n) :
    zeroState (n+1) (Fin.cons true u) = 0 := by
  unfold zeroState
  have h : (Fin.cons true u : Bits (n+1)) ≠ (fun _ => false) := by
    intro h
    have hh := congrFun h 0
    simp at hh
  simp [h]

theorem valid_liftTail {n : ℕ} (op : Op n) (h : op.valid) : op.liftTail.valid := by
  cases op with
  | diag f => exact fun x => h (Fin.tail x)
  | one i U => exact h

theorem diag_liftTail {n : ℕ} (op : Op n) : op.liftTail.nDiag = op.nDiag := by
  cases op <;> rfl

theorem prep_magnitudes (n : ℕ) (w : Bits n → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : normalizedReal w) :
    ∃ ops : List (Op n), (∀ op ∈ ops, op.valid) ∧
      ops.length = 3*n ∧ (ops.map Op.nDiag).sum = n ∧
      eval ops (zeroState n) = fun x => (w x : ℂ) := by
  induction n with
  | zero =>
    refine ⟨[], by simp, by simp, by simp, ?_⟩
    funext x
    have ex : x = fun _ => false := Subsingleton.elim _ _
    have hh : w x ^ 2 = 1 := by
      have hh2 : (∑ y : Bits 0, w y ^ 2) = w x ^ 2 := by
        rw [Finset.sum_eq_single x]
        · intro y hy hne; exact False.elim (hne (Subsingleton.elim _ _))
        · intro hbad; exact False.elim (hbad (Finset.mem_univ _))
      exact hh2.symm.trans hn
    have h1 : w x = 1 := by nlinarith [hw x]
    have h2 : w (fun _ => false) = 1 := ex ▸ h1
    simp [eval, zeroState, ex, h2]
  | succ n ih =>
    obtain ⟨ops, hv, hl, hd, he⟩ := ih (childMass w) (childMass_nonneg w) (childMass_normalized w hn)
    let tail := ops.map Op.liftTail
    let head : List (Op (n+1)) := [.one 0 Qadj, .diag (phaseCoeffs w), .one 0 Q]
    refine ⟨tail ++ head, ?_, ?_, ?_, ?_⟩
    · intro op ho
      simp only [List.mem_append] at ho
      rcases ho with ho | ho
      · obtain ⟨op', hop, rfl⟩ := List.mem_map.mp ho
        exact valid_liftTail _ (hv _ hop)
      · simp [head] at ho
        rcases ho with rfl | rfl | rfl
        · exact Qadjvalid
        · exact phaseCoeffs_valid w
        · exact Qvalid
    · simp [tail, head, hl]; omega
    · have hmap : List.map Op.nDiag tail = List.map Op.nDiag ops := by
        simp [tail, List.map_map, Function.comp_def, diag_liftTail]
      rw [List.map_append, List.sum_append, hmap, hd]
      simp [head, Op.nDiag]
    · rw [eval_append]
      apply head_rotation
      · intro u
        rw [eval_map_liftTail]
        have h : (fun v => zeroState (n+1) (Fin.cons false v)) = zeroState n := by
          funext v; exact zeroState_cons_false v
        rw [h, he]
      · intro u
        rw [eval_map_liftTail]
        have h : (fun v => zeroState (n+1) (Fin.cons true v)) = fun _ => 0 := by
          funext v; exact zeroState_cons_true v
        rw [h, eval_zero]

end
end StateFactor
namespace StateFactor
noncomputable section

def statePhase {n : ℕ} (ψ : State n) (x : Bits n) : ℂ :=
  if ψ x = 0 then 1 else ψ x / (‖ψ x‖ : ℂ)

theorem statePhase_valid {n : ℕ} (ψ : State n) (x : Bits n) :
    Complex.normSq (statePhase ψ x) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  by_cases h : ψ x = 0
  · simp [statePhase, h]
  · have hh : ‖ψ x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [statePhase, h, norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg _), hh]

theorem statePhase_mul {n : ℕ} (ψ : State n) (x : Bits n) :
    statePhase ψ x * (‖ψ x‖ : ℂ) = ψ x := by
  by_cases h : ψ x = 0
  · simp [statePhase, h]
  · have hh : (‖ψ x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp [statePhase, h, hh]

theorem exact_state_factorization (n : ℕ) (ψ : State n)
    (h : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ ops : List (Op n), (∀ op ∈ ops, op.valid) ∧
      ops.length = 3*n+1 ∧ (ops.map Op.nDiag).sum = n+1 ∧
      eval ops (zeroState n) = ψ := by
  obtain ⟨ops,hv,hl,hd,he⟩ := prep_magnitudes n (fun x => ‖ψ x‖)
    (fun x => norm_nonneg _) h
  refine ⟨ops ++ [.diag (statePhase ψ)], ?_, ?_, ?_, ?_⟩
  · intro op hop
    simp only [List.mem_append, List.mem_singleton] at hop
    rcases hop with hop | rfl
    · exact hv _ hop
    · exact statePhase_valid ψ
  · simp [hl]
  · simp [hd, Op.nDiag]
  · rw [eval_append, he]
    funext x
    exact statePhase_mul ψ x

#print axioms exact_state_factorization
end
end StateFactor
