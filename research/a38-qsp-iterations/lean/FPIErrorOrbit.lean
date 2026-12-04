module
public import FPIIntegerStep

@[expose] public section
open scoped Matrix
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def advance : ℕ→IState→IState
  | 0,x=>x
  | n+1,x=>advance n (intStep x)

theorem advance_add (a b:ℕ) (x:IState) :
    advance (a+b) x=advance b (advance a x) := by
  induction a generalizing x with
  | zero=>simp [advance]
  | succ a ih=>
    rw [Nat.succ_add,advance,advance,ih]

def intOrbit (n:ℕ) : IState := advance n izero

theorem intOrbit_succ (n:ℕ) : intOrbit (n+1)=intStep (intOrbit n) := by
  unfold intOrbit
  rw [advance_add]
  rfl

def orbitBudget (n:ℕ) : ℝ := ((10:ℝ)^n-1)*((10^20:ℝ)/(Q:ℝ))
theorem orbitBudget_nonneg (n:ℕ) : 0≤orbitBudget n := by
  have h:1≤(10:ℝ)^n:=one_le_pow₀ (by norm_num)
  exact mul_nonneg (sub_nonneg.mpr h) (div_nonneg (by norm_num) Qr_pos.le)
theorem orbitBudget_succ (n:ℕ) :
    (10^20:ℝ)/(Q:ℝ)+10*orbitBudget n≤orbitBudget (n+1) := by
  unfold orbitBudget
  rw [pow_succ]
  have hp:0≤(10^20:ℝ)/(Q:ℝ):=div_nonneg (by norm_num) Qr_pos.le
  apply sub_nonneg.mp
  convert (mul_nonneg (by norm_num:0≤(8:ℝ)) hp) using 1 <;> ring

theorem Q_huge : (10^576:ℝ)<(Q:ℝ) := by
  exact_mod_cast (show (10:ℤ)^576<Q by decide)
theorem orbitBudget_small (n:ℕ) (hn:n≤554) : orbitBudget n<1/100 := by
  have hpow:(10:ℝ)^n≤(10:ℝ)^554:=pow_le_pow_right₀ (by norm_num) hn
  calc
    _ ≤ (10^574:ℝ)/(Q:ℝ):=by
      unfold orbitBudget
      rw [show ((10:ℝ)^n-1)*((10^20:ℝ)/(Q:ℝ))=
        (((10:ℝ)^n-1)*(10^20:ℝ))/(Q:ℝ) by ring]
      apply div_le_div_of_nonneg_right _ Qr_pos.le
      norm_num at hpow ⊢
      linarith
    _ < _:=by
      rw [div_lt_iff₀ Qr_pos]
      have h:=Q_huge
      norm_num at h ⊢
      linarith

theorem coord_diff_abs (x y:S3) (i:Fin 3) : |x i-y i|≤‖x-y‖ := by
  simpa only [Pi.sub_apply] using coord_abs (x-y) i

/-- Exact integer angle bounds certified alongside each finite orbit row. -/
def Safe (x:IState) : Prop :=
  |x.E|≤8*Q ∧ |x.u|≤8*Q ∧ |x.w|≤8*Q ∧ |x.E-x.w|≤8*Q

instance (x:IState) : Decidable (Safe x) := by
  unfold Safe
  infer_instance

theorem safe_val {a:ℤ} (h:|a|≤8*Q) : |val a|≤8 := by
  have hr:|(a:ℝ)|≤8*(Q:ℝ):=by exact_mod_cast h
  unfold val
  rw [abs_div,abs_of_pos Qr_pos,div_le_iff₀ Qr_pos]
  exact hr

theorem safe_vals (x:IState) (h:Safe x) :
    |val x.E|≤8 ∧ |val x.u|≤8 ∧ |val x.w|≤8 ∧ |val (x.E-x.w)|≤8 :=
  ⟨safe_val h.1,safe_val h.2.1,safe_val h.2.2.1,safe_val h.2.2.2⟩

theorem safe_extend (n:ℕ) (h:∀ j<n,Safe (intOrbit j))
    (hn:Safe (intOrbit n)) : ∀ j<n+1,Safe (intOrbit j) := by
  intro j hj
  by_cases he:j=n
  · simpa [he] using hn
  · exact h j (by omega)

/-- The exact scalar FPI and the integer replay stay within a proved error
budget for every one of the 554 steps. No interval or floating-point
oracle is part of the statement or the induction. -/
theorem intOrbit_error (hSafe:∀ j<554,Safe (intOrbit j)) (n:ℕ) (hn:n≤554) :
    ‖valState (intOrbit n)-orbit alphaStar n‖≤orbitBudget n := by
  induction n with
  | zero=>
    have he:valState (intOrbit 0)=(0:S3):=by
      funext i
      fin_cases i <;> simp [intOrbit,advance,izero,valState,state3]
    rw [he]
    simp [orbit,orbitBudget]
  | succ n ih=>
    let x:=intOrbit n
    have hprev:‖valState x-orbit alphaStar n‖≤orbitBudget n:=ih (by omega)
    obtain ⟨hEt,hut,hwt,htt⟩:=safe_vals x (hSafe n (by omega))
    rw [intOrbit_succ,orbit]
    calc
      _ ≤ ‖valState (intStep x)-step alphaStar (valState x)‖+
          ‖step alphaStar (valState x)-step alphaStar (orbit alphaStar n)‖:=
        by simpa only [dist_eq_norm] using (dist_triangle
          (valState (intStep x)) (step alphaStar (valState x)) (step alphaStar (orbit alphaStar n)))
      _ ≤ (10^20:ℝ)/(Q:ℝ)+10*orbitBudget n:=add_le_add
        (intStep_error x hEt hut hwt htt)
        ((step_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left hprev (by norm_num)))
      _ ≤ _:=orbitBudget_succ n

#print axioms intOrbit_error
end
end A38FPI
