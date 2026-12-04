module

public import CausalProof.BoxNoExact
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Exact finite-horizon support-error lower bound for actual wirings.
The total-variation error of any output law is at least its probability
of violating the target modular relation. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SameOrderBox
open scoped BigOperators
variable {d : ℕ → ℕ} {e : ℕ}

/-- A finite-horizon protocol has arbitrary adaptive local input rules,
and deterministic final functions on each actual local transcript. -/
structure FiniteProtocol (d : ℕ → ℕ) (e n : ℕ) where
  inputA : Inputs d
  inputB : Inputs d
  outputA : Bool → History d n → ZMod e
  outputB : Bool → History d n → ZMod e

def finiteMap {n : ℕ} (P : FiniteProtocol d e n) (x y : Bool) : PrefixShift d :=
  wiring d P.inputA P.inputB x y

def finiteLoop {n : ℕ} (P : FiniteProtocol d e n) : PrefixShift d :=
  PrefixShift.thenMap (finiteMap P false true).symm
    (PrefixShift.thenMap (finiteMap P true true)
      (PrefixShift.thenMap (finiteMap P true false).symm (finiteMap P false false)))

def finiteSupport {n : ℕ} (P : FiniteProtocol d e n) : Prop :=
  ∀ x y (a : History d n),
    P.outputB y ((finiteMap P x y).apply n a) =
      P.outputA x a + bitProduct x y e

theorem finite_cocycle {n : ℕ} (P : FiniteProtocol d e n) (hP : finiteSupport P)
    (a : History d n) :
    P.outputA false ((finiteLoop P).apply n a) = P.outputA false a+1 := by
  let b0 := (finiteMap P false false).apply n a
  let a1 := (finiteMap P true false).symm.apply n b0
  let b1 := (finiteMap P true true).apply n a1
  let a0 := (finiteMap P false true).symm.apply n b1
  have h0 := hP false false a
  change P.outputB false b0 = _ at h0
  have h1 := hP true false a1
  have h10 : (finiteMap P true false).apply n a1 = b0 :=
    (finiteMap P true false).apply_symm_right b0
  rw [h10] at h1
  have h2 := hP true true a1
  change P.outputB true b1 = _ at h2
  have h3 := hP false true a0
  have h01 : (finiteMap P false true).apply n a0 = b1 :=
    (finiteMap P false true).apply_symm_right b1
  rw [h01] at h3
  have hloop : (finiteLoop P).apply n a = a0 := by
    simp only [finiteLoop,PrefixShift.apply_thenMap,a0,b1,a1,b0]
  rw [hloop]
  simp [bitProduct] at h0 h1 h2 h3
  calc
    P.outputA false a0 = P.outputB true b1 := h3.symm
    _ = P.outputA true a1+1 := h2
    _ = P.outputB false b0+1 := congrArg (fun z => z+1) h1.symm
    _ = P.outputA false a+1 := congrArg (fun z => z+1) h0

theorem finite_exact_divides {n : ℕ} (P : FiniteProtocol d e n) (hP : finiteSupport P)
    (a : History d n) : e ∣ capacity d n := by
  let T := finiteLoop P
  have h : ∀ k, P.outputA false ((T.power k).apply n a) =
      P.outputA false a+(k:ZMod e) := by
    intro k
    induction k with
    | zero => simp [PrefixShift.power]
    | succ k ih =>
      rw [PrefixShift.power,PrefixShift.apply_thenMap]
      rw [finite_cocycle P hP,ih,Nat.cast_succ,add_assoc]
  have hh := h (capacity d n)
  rw [T.apply_exponent] at hh
  have hz : (capacity d n : ZMod e) = 0 :=
    add_left_cancel (hh.symm.trans (add_zero _).symm)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

variable [∀ j, NeZero (d j)]

noncomputable def badSet {n : ℕ} (P : FiniteProtocol d e n) (x y : Bool) :
    Finset (History d n) := by
  classical
  exact Finset.univ.filter (fun a =>
    P.outputB y ((finiteMap P x y).apply n a) ≠
      P.outputA x a+bitProduct x y e)

noncomputable def badTotal {n : ℕ} (P : FiniteProtocol d e n) : ℕ :=
  (badSet P false false).card+(badSet P false true).card+
    (badSet P true false).card+(badSet P true true).card

noncomputable def averageBad {n : ℕ} (P : FiniteProtocol d e n) : ℚ :=
  (badTotal P:ℚ)/(4*(capacity d n:ℚ))

/-- If the target alphabet does not divide the exact number of uniform
resource histories, at least one input/history pair must fail. -/
theorem finite_bad_positive {n : ℕ} (P : FiniteProtocol d e n)
    (hdiv : ¬ e ∣ capacity d n) : 1 ≤ badTotal P := by
  classical
  by_contra hn
  have hz : badTotal P=0 := by omega
  have hP : finiteSupport P := by
    intro x y a
    by_contra hf
    have hm : a∈badSet P x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    have hp := Finset.card_pos.mpr ⟨a,hm⟩
    cases x <;> cases y <;> unfold badTotal at hz <;> omega
  obtain ⟨a⟩ : Nonempty (History d n) := Fintype.card_pos_iff.mp (by simpa using capacity_pos d n)
  exact hdiv (finite_exact_divides P hP a)

theorem finite_average_error_lower {n : ℕ} (P : FiniteProtocol d e n)
    (hdiv : ¬ e ∣ capacity d n) :
    1/(4*(capacity d n:ℚ)) ≤ averageBad P := by
  have h := finite_bad_positive P hdiv
  have hh : (1:ℚ)≤badTotal P := by exact_mod_cast h
  unfold averageBad
  exact div_le_div_of_nonneg_right hh (by positivity)

#print axioms finite_exact_divides
#print axioms finite_bad_positive
#print axioms finite_average_error_lower
end SameOrderBox
