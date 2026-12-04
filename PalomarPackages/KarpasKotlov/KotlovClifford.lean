module

public import KotlovCube
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-! Exact signed Clifford coordinate flips, over any commutative ring for
polynomial specialization, and local scaled isometries over the rationals. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
open scoped BigOperators
namespace KotlovOrientation

abbrev Vec (R : Type*) (n : ℕ) := Vertex n → R
variable {n : ℕ}

section Ring
variable (R : Type*) [CommRing R]

def bitSign (b : Bool) : R := if b then -1 else 1

theorem bitSign_neg (b : Bool) : bitSign R (!b) = -bitSign R b := by
  cases b <;> simp [bitSign]

theorem bitSign_sq (b : Bool) : bitSign R b * bitSign R b = 1 := by
  cases b <;> simp [bitSign]

def sign (x : Vertex n) (i : Fin n) : R :=
  ∏ j ∈ (univ.filter (fun j : Fin n => j < i)), bitSign R (x j)

theorem sign_sq (x : Vertex n) (i : Fin n) :
    sign R x i * sign R x i = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => bitSign_sq R (x j))

theorem sign_flip (x : Vertex n) (i j : Fin n) :
    sign R (flip x j) i = if j < i then -sign R x i else sign R x i := by
  classical
  let B : Finset (Fin n) := univ.filter (fun q => q < i)
  change (∏ q ∈ B, bitSign R (flip x j q)) =
    if j < i then -(∏ q ∈ B, bitSign R (x q)) else ∏ q ∈ B, bitSign R (x q)
  split_ifs with hj
  · have hmem : j ∈ B := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [← Finset.mul_prod_erase B (fun q => bitSign R (flip x j q)) hmem,
      ← Finset.mul_prod_erase B (fun q => bitSign R (x q)) hmem]
    rw [flip_same,bitSign_neg]
    have hr : (∏ q ∈ B.erase j, bitSign R (flip x j q)) =
        ∏ q ∈ B.erase j, bitSign R (x q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [flip_other x j q (Finset.mem_erase.mp hq).1]
    rw [hr]
    ring
  · apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ j := by
      intro he
      subst q
      exact hj (mem_filter.mp hq).2
    rw [flip_other x j q hne]

@[simp] theorem sign_flip_same (x : Vertex n) (i : Fin n) :
    sign R (flip x i) i = sign R x i := by rw [sign_flip]; simp

def shift (i : Fin n) (w : Vec R n) : Vec R n :=
  fun x => sign R x i * w (flip x i)

theorem shift_sq (i : Fin n) (w : Vec R n) : shift R i (shift R i w) = w := by
  funext x
  simp only [shift,sign_flip_same,flip_twice,← mul_assoc,sign_sq,one_mul]

theorem shift_anti (i j : Fin n) (h : i ≠ j) (w : Vec R n) :
    shift R i (shift R j w) = fun x => -shift R j (shift R i w) x := by
  funext x
  simp only [shift,sign_flip]
  rw [flip_comm x i j]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt,not_lt_of_ge hlt.le]; ring
  · simp [hgt,not_lt_of_ge hgt.le]; ring

def weighted (v : Fin n → R) (w : Vec R n) : Vec R n :=
  fun x => ∑ i : Fin n, v i * shift R i w x

theorem weighted_add (v : Fin n → R) (w z : Vec R n) :
    weighted R v (w+z) = weighted R v w + weighted R v z := by
  funext x
  simp only [weighted,shift,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem weighted_smul (v : Fin n → R) (c : R) (w : Vec R n) :
    weighted R v (c • w) = c • weighted R v w := by
  funext x
  simp only [weighted,shift,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem weighted_zero (v : Fin n → R) :
    weighted R v (0 : Vec R n) = 0 := by
  funext x
  simp [weighted,shift]

theorem weighted_single (i : Fin n) (c : R) (w : Vec R n) :
    weighted R (fun j => if j = i then c else 0) w = c • shift R i w := by
  funext x
  unfold weighted
  rw [Finset.sum_eq_single i]
  · simp [smul_eq_mul]
  · intro j _ h
    simp [h]
  · simp

end Ring

section Map
variable {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)

theorem map_sign (x : Vertex n) (i : Fin n) :
    f (sign R x i) = sign T x i := by
  unfold sign
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  cases h : x j <;> simp [bitSign,h]

theorem map_weighted (v : Fin n → R) (w : Vec R n) :
    (fun x => f (weighted R v w x)) =
      weighted T (fun i => f (v i)) (fun x => f (w x)) := by
  funext x
  simp only [weighted,map_sum,map_mul,shift,map_sign]
end Map

def dot (w z : Vec ℚ n) : ℚ := ∑ x : Vertex n, w x * z x

def energy (w : Vec ℚ n) : ℚ := dot w w

theorem dot_comm (w z : Vec ℚ n) : dot w z = dot z w := by
  unfold dot
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem dot_shift (i : Fin n) (w z : Vec ℚ n) :
    dot (shift ℚ i w) z = dot w (shift ℚ i z) := by
  unfold dot
  refine Fintype.sum_equiv (flipEquiv i) _ _ ?_
  intro x
  change (sign ℚ x i * w (flip x i)) * z x =
    w (flip x i) * (sign ℚ (flip x i) i * z (flip (flip x i) i))
  rw [sign_flip_same,flip_twice]
  ring

theorem dot_neg_right (w z : Vec ℚ n) :
    dot w (fun x => -z x) = -dot w z := by
  simp [dot,mul_neg,Finset.sum_neg_distrib]

theorem dot_cross (w : Vec ℚ n) (i j : Fin n) (h : i ≠ j) :
    dot (shift ℚ i w) (shift ℚ j w) = 0 := by
  have he : dot (shift ℚ i w) (shift ℚ j w) =
      -dot (shift ℚ i w) (shift ℚ j w) := calc
    _ = dot w (shift ℚ i (shift ℚ j w)) := dot_shift i _ _
    _ = dot w (fun x => -shift ℚ j (shift ℚ i w) x) := by rw [shift_anti ℚ i j h]
    _ = -dot w (shift ℚ j (shift ℚ i w)) := dot_neg_right _ _
    _ = -dot (shift ℚ j w) (shift ℚ i w) := by rw [dot_shift]
    _ = -dot (shift ℚ i w) (shift ℚ j w) := by rw [dot_comm (shift ℚ j w) (shift ℚ i w)]
  linarith

theorem dot_diag (w : Vec ℚ n) (i : Fin n) :
    dot (shift ℚ i w) (shift ℚ i w) = energy w := by
  simpa [energy,shift_sq] using dot_shift i w (shift ℚ i w)

theorem dot_weighted_left (v : Fin n → ℚ) (w z : Vec ℚ n) :
    dot (weighted ℚ v w) z = ∑ i : Fin n, v i * dot (shift ℚ i w) z := by
  unfold dot weighted
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem dot_weighted_right (v : Fin n → ℚ) (w z : Vec ℚ n) :
    dot w (weighted ℚ v z) = ∑ i : Fin n, v i * dot w (shift ℚ i z) := by
  rw [dot_comm w (weighted ℚ v z),dot_weighted_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_comm (shift ℚ i z) w]

/-- Exact squared norm identity; no square roots or numerical approximation. -/
theorem weighted_energy (v : Fin n → ℚ) (w : Vec ℚ n) :
    energy (weighted ℚ v w) = (∑ i : Fin n, v i * v i) * energy w := by
  unfold energy at ⊢
  rw [dot_weighted_left]
  simp_rw [dot_weighted_right]
  have he (i : Fin n) :
      (∑ j : Fin n, v j * dot (shift ℚ i w) (shift ℚ j w)) =
      v i * dot w w := by
    rw [Finset.sum_eq_single i]
    · rw [dot_diag]
      rfl
    · intro j _ hj
      rw [dot_cross w i j (Ne.symm hj),mul_zero]
    · simp
  simp_rw [he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end KotlovOrientation
