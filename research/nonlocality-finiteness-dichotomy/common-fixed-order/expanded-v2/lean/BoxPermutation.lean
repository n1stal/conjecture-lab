module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section


/-! A denominator obstruction independent of the order of finite queries.
Only the bijection of the complete labelled transcripts is needed. A concrete
finite adaptive/crossed wiring gives such a bijection by first reconstructing
the local input vector on one side, then reconstructing the outcomes on the
other side along that party's own query tree; the reconstruction reverses. -/
namespace FiniteBoxPermutation
open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Counts of fibers are transported by a genuine bijection. -/
theorem filter_card_equiv (T : Ω ≃ Ω) (p : Ω → Prop) [DecidablePred p] :
    ((univ : Finset Ω).filter (fun a => p (T a))).card =
      ((univ : Finset Ω).filter p).card := by
  classical
  have he : ((univ : Finset Ω).filter (fun a => p (T a))).map T.toEmbedding =
      ((univ : Finset Ω).filter p) := by
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,h⟩ := mem_map.mp hb
      change T a = b at h
      subst b
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · intro hb
      refine mem_map.mpr ⟨T.symm b, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, by simpa only [T.apply_symm_apply] using
          (mem_filter.mp hb).2⟩
      · exact T.apply_symm_apply b
  rw [← he,card_map]

variable {e : ℕ} [NeZero e]

noncomputable def fiberCount (f : Ω → ZMod e) (v : ZMod e) : ℕ :=
  ((univ : Finset Ω).filter (fun a => f a = v)).card

/-- A permutation advancing an e-valued function by one forces its
finite domain size to be divisible by e. This does not use any common
ordering, tree exponent, or prime-power assumption. -/
theorem increment_dvd_card (T : Ω ≃ Ω) (f : Ω → ZMod e)
    (h : ∀ a, f (T a) = f a + 1) : e ∣ Fintype.card Ω := by
  classical
  have hf : ∀ v : ZMod e, fiberCount f (v+1) = fiberCount f v := by
    intro v
    unfold fiberCount
    have he : ((univ : Finset Ω).filter (fun a => f (T a) = v+1)) =
        (univ : Finset Ω).filter (fun a => f a = v) := by
      ext a
      simp only [mem_filter,mem_univ,true_and,h]
      exact ⟨add_right_cancel,fun ha => congrArg (fun u => u+1) ha⟩
    rw [← filter_card_equiv T (fun a => f a = v+1),he]
  have hn : ∀ k : ℕ, fiberCount f (k:ZMod e) = fiberCount f 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ,hf,ih]
  let c := fiberCount f 0
  have hall : ∀ v : ZMod e, fiberCount f v = c := by
    intro v
    have hv := hn v.val
    rw [ZMod.natCast_zmod_val] at hv
    exact hv
  have hs : (∑ v : ZMod e, fiberCount f v) = Fintype.card Ω := by
    unfold fiberCount
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  simp only [hall,Finset.sum_const,card_univ,ZMod.card,Nat.nsmul_eq_mul] at hs
  exact ⟨c,hs.symm⟩

/-- Paired finite uniform complete transcripts. The pairing may be any
bijection, and outputs are local functions of their own transcript/input. -/
structure Wiring (Ω : Type*) (e : ℕ) where
  map : Bool → Bool → Ω ≃ Ω
  alice : Bool → Ω → ZMod e
  bob : Bool → Ω → ZMod e

def shift (x y : Bool) (e : ℕ) : ZMod e := if x && y then 1 else 0

def Perfect (P : Wiring Ω e) : Prop :=
  ∀ x y a, P.bob y (P.map x y a) = P.alice x a + shift x y e

/-- Four-input support gives an increment cocycle, for arbitrary bijective
pairings. All four maps refer to the actual same-input local functions. -/
theorem perfect_dvd_card (P : Wiring Ω e) (hP : Perfect P) :
    e ∣ Fintype.card Ω := by
  let T := (((P.map false false).trans (P.map true false).symm).trans
    (P.map true true)).trans (P.map false true).symm
  apply increment_dvd_card T (P.alice false)
  intro a
  let b0 := P.map false false a
  let a1 := (P.map true false).symm b0
  let b1 := P.map true true a1
  let a0 := (P.map false true).symm b1
  have h00 := hP false false a
  change P.bob false b0 = _ at h00
  have h10 := hP true false a1
  have h10' : P.map true false a1 = b0 := (P.map true false).apply_symm_apply b0
  rw [h10'] at h10
  have h11 := hP true true a1
  change P.bob true b1 = _ at h11
  have h01 := hP false true a0
  have h01' : P.map false true a0 = b1 := (P.map false true).apply_symm_apply b1
  rw [h01'] at h01
  change P.alice false a0 = P.alice false a + 1
  simp [shift] at h00 h10 h11 h01
  calc
    P.alice false a0 = P.bob true b1 := h01.symm
    _ = P.alice true a1+1 := h11
    _ = P.bob false b0+1 := congrArg (fun z => z+1) h10.symm
    _ = P.alice false a+1 := congrArg (fun z => z+1) h00

noncomputable def bad (P : Wiring Ω e) (x y : Bool) : Finset Ω := by
  classical
  exact univ.filter (fun a => P.bob y (P.map x y a) ≠ P.alice x a + shift x y e)

noncomputable def badCount (P : Wiring Ω e) : ℕ :=
  (bad P false false).card + (bad P false true).card +
  (bad P true false).card + (bad P true true).card

theorem bad_positive (P : Wiring Ω e) (h : ¬ e ∣ Fintype.card Ω) :
    1 ≤ badCount P := by
  classical
  by_contra hn
  have hz : badCount P = 0 := by omega
  apply h
  apply perfect_dvd_card P
  intro x y a
  by_contra hf
  have hm : a ∈ bad P x y := mem_filter.mpr ⟨mem_univ _,hf⟩
  have hp := card_pos.mpr ⟨a,hm⟩
  unfold badCount at hz
  cases x <;> cases y <;> omega

/-- Average over four uniform inputs and the complete finite labelled
resource outcomes. In particular this bounds average total variation
from the target, which has zero mass outside its modular support. -/
noncomputable def averageSupportError (P : Wiring Ω e) : ℚ :=
  (badCount P:ℚ)/(4*(Fintype.card Ω:ℚ))

theorem average_support_error_lower (P : Wiring Ω e)
    (h : ¬ e ∣ Fintype.card Ω) :
    1/(4*(Fintype.card Ω:ℚ)) ≤ averageSupportError P := by
  have hh : (1:ℚ) ≤ badCount P := by exact_mod_cast bad_positive P h
  unfold averageSupportError
  apply div_le_div_of_nonneg_right hh
  exact mul_nonneg (by decide) (Nat.cast_nonneg _)

#print axioms increment_dvd_card
#print axioms perfect_dvd_card
#print axioms average_support_error_lower
end FiniteBoxPermutation
