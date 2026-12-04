module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Elementary rational Frobenius lower bound for independent eigenvectors of a
real-symmetric-type matrix. The proof uses rank-one deflation, not the spectral
theorem, square roots, or a numerical certificate. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgCross
namespace Frob
variable {κ ι : Type*} [Fintype κ] [DecidableEq ι]

def dot (v w : κ → ℚ) : ℚ := ∑ x : κ, v x * w x

def act (L : κ → κ → ℚ) (v : κ → ℚ) (x : κ) : ℚ :=
  ∑ y : κ, L x y * v y

def Symm (L : κ → κ → ℚ) : Prop := ∀ x y, L x y = L y x

def energy (L : κ → κ → ℚ) : ℚ := ∑ x : κ, ∑ y : κ, (L x y)^2

def IndependentOn (s : Finset ι) (v : ι → κ → ℚ) : Prop :=
  ∀ c : ι → ℚ, (∀ x, ∑ j ∈ s, c j * v j x = 0) →
    ∀ j ∈ s, c j = 0

lemma independent_nonzero {s : Finset ι} {v : ι → κ → ℚ}
    (H : IndependentOn s v) {i : ι} (hi : i ∈ s) : ∃ x, v i x ≠ 0 := by
  classical
  by_contra h
  have hzero (x : κ) : v i x = 0 := by
    by_contra h'
    exact h ⟨x,h'⟩
  let c : ι → ℚ := fun j => if j = i then 1 else 0
  have hz (x : κ) : ∑ j ∈ s, c j * v j x = 0 := by
    rw [Finset.sum_eq_single i]
    · simp [c,hzero]
    · intro j _ hj
      simp [c,hj]
    · intro hi'
      exact (hi' hi).elim
  have hc := H c hz i hi
  norm_num [c] at hc

lemma dot_self_pos {v : κ → ℚ} (hv : ∃ x, v x ≠ 0) : 0 < dot v v := by
  classical
  obtain ⟨x,hx⟩ := hv
  unfold dot
  have hx0 : (0:ℚ) < v x * v x := mul_self_pos.mpr hx
  have hle :
      v x * v x ≤ ∑ y : κ, v y * v y :=
    Finset.single_le_sum (fun y _ => mul_self_nonneg (v y)) (Finset.mem_univ x)
  exact hx0.trans_le hle

lemma symmetry_dot {L : κ → κ → ℚ} (hL : Symm L) (v w : κ → ℚ) :
    dot (act L v) w = dot v (act L w) := by
  classical
  unfold dot act
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hL y x]
  ring

lemma act_sub_scaled (L : κ → κ → ℚ) (v w : κ → ℚ) (c : ℚ) (x : κ) :
    act L (fun y => w y - c*v y) x = act L w x - c*act L v x := by
  classical
  unfold act
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma dot_sub_scaled (v w u : κ → ℚ) (c : ℚ) :
    dot v (fun y => w y - c*u y) = dot v w - c*dot v u := by
  classical
  unfold dot
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma dot_eigen_distinct {L : κ → κ → ℚ} (hL : Symm L)
    (v w : κ → ℚ) (a b : ℚ)
    (hv : ∀ x, act L v x = a*v x) (hw : ∀ x, act L w x = b*w x)
    (hab : a ≠ b) : dot v w = 0 := by
  classical
  have h1 : dot (act L v) w = a*dot v w := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hv x]
    ring
  have h2 : dot v (act L w) = b*dot v w := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hw x]
    ring
  have he := symmetry_dot hL v w
  rw [h1,h2] at he
  have hz : (a-b)*dot v w = 0 := by
    calc
      (a-b)*dot v w = a*dot v w - b*dot v w := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)

/-- Remove the rank-one matrix c.v.v^T. -/
def deflate (L : κ → κ → ℚ) (c : ℚ) (v : κ → ℚ) (x y : κ) : ℚ :=
  L x y - c*v x*v y

lemma deflate_symm {L : κ → κ → ℚ} (hL : Symm L) (c : ℚ) (v : κ → ℚ) :
    Symm (deflate L c v) := by
  intro x y
  unfold deflate
  rw [hL x y]
  ring

lemma deflate_act (L : κ → κ → ℚ) (c : ℚ) (v w : κ → ℚ) (x : κ) :
    act (deflate L c v) w x = act L w x - (c*v x)*dot v w := by
  classical
  unfold act deflate dot
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma energy_deflate (L : κ → κ → ℚ) (ev : ℚ) (v : κ → ℚ)
    (hv : ∀ x, act L v x = ev*v x) (hd : dot v v ≠ 0) :
    energy (deflate L (ev/dot v v) v) = energy L - ev^2 := by
  classical
  let d := dot v v
  let c := ev/d
  have hcd : c*d = ev := div_mul_cancel₀ _ hd
  have hx (x : κ) :
      (∑ y : κ, (deflate L c v x y)^2) =
        (∑ y : κ, (L x y)^2) - (2*c*ev-c^2*d)*(v x*v x) := by
    calc
      (∑ y : κ, (deflate L c v x y)^2)
          = ∑ y : κ, ((L x y)^2 - (2*c*v x)*(L x y*v y) +
              (c*v x)^2*(v y*v y)) := by
            apply Finset.sum_congr rfl
            intro y _
            unfold deflate
            ring
      _ = (∑ y : κ, (L x y)^2) - (2*c*v x)*(act L v x) +
            (c*v x)^2*d := by
            unfold act d dot
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ←Finset.mul_sum, ←Finset.mul_sum]
      _ = _ := by rw [hv x]; ring
  calc
    energy (deflate L (ev/dot v v) v)
        = ∑ x : κ, ((∑ y : κ, (L x y)^2) - (2*c*ev-c^2*d)*(v x*v x)) := by
            unfold energy
            exact Finset.sum_congr rfl fun x _ => hx x
    _ = energy L - (2*c*ev-c^2*d)*d := by
          unfold energy d dot
          rw [Finset.sum_sub_distrib, ←Finset.mul_sum]
    _ = energy L - (2*(c*d)*ev-(c*d)^2) := by ring
    _ = energy L - ev^2 := by rw [hcd]; ring

/-- Removing a pivot and subtracting arbitrary multiples from the remaining
columns preserves independence. -/
lemma independent_project {s : Finset ι} {i : ι} (hi : i ∉ s)
    {v : ι → κ → ℚ} (I : IndependentOn (insert i s) v)
    (c : ι → ℚ) : IndependentOn s (fun j x => v j x - c j*v i x) := by
  classical
  intro t ht j hj
  let b : ℚ := ∑ r ∈ s, t r*c r
  let t' : ι → ℚ := fun k => if k=i then -b else t k
  have heq (x : κ) :
      (∑ r ∈ s, t r*(v r x-c r*v i x)) =
      (∑ r ∈ s, t r*v r x) - b*v i x := by
    unfold b
    rw [Finset.sum_mul, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hz (x : κ) : ∑ r ∈ insert i s, t' r * v r x = 0 := by
    rw [Finset.sum_insert hi]
    have hs : (∑ r ∈ s, t' r * v r x) = ∑ r ∈ s, t r * v r x := by
      apply Finset.sum_congr rfl
      intro r hr
      have hri : r ≠ i := fun h => hi (h ▸ hr)
      simp [t',hri]
    rw [hs]
    simp only [t',ite_eq_left rfl]
    have htx := ht x
    rw [heq x] at htx
    linarith
  have htj := I t' hz j (Finset.mem_insert_of_mem hj)
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simpa [t',hji] using htj

/-- The sum of squares of eigenvalues attached to linearly independent
eigenvectors is bounded by the total squared matrix entries. -/
theorem lower (s : Finset ι) (L : κ → κ → ℚ) (hL : Symm L)
    (v : ι → κ → ℚ) (ev : ι → ℚ) (I : IndependentOn s v)
    (hE : ∀ j ∈ s, ∀ x, act L (v j) x = ev j*v j x) :
    ∑ j ∈ s, (ev j)^2 ≤ energy L := by
  classical
  induction s using Finset.induction_on generalizing L v with
  | empty =>
    simp only [Finset.sum_empty]
    unfold energy
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  | @insert i s hi IH =>
    have hvi := independent_nonzero I (Finset.mem_insert_self i s)
    let d := dot (v i) (v i)
    have hd : d ≠ 0 := ne_of_gt (dot_self_pos hvi)
    let c : ι → ℚ := fun j => dot (v i) (v j)/d
    let w : ι → κ → ℚ := fun j x => v j x-c j*v i x
    let L' := deflate L (ev i/d) (v i)
    have hL' : Symm L' := deflate_symm hL _ _
    have hI : IndependentOn s w := independent_project hi I c
    have hEi := hE i (Finset.mem_insert_self i s)
    have hW (j : ι) (hj : j ∈ s) (x : κ) :
        act L' (w j) x = ev j*w j x := by
      have hEj := hE j (Finset.mem_insert_of_mem hj)
      have hcd : c j*d = dot (v i) (v j) := div_mul_cancel₀ _ hd
      have hz : dot (v i) (w j) = 0 := by
        unfold w
        rw [dot_sub_scaled, ←show d = dot (v i) (v i) from rfl, hcd, sub_self]
      have heig : act L (w j) x = ev j*w j x := by
        unfold w
        rw [act_sub_scaled, hEj x, hEi x]
        by_cases hsame : ev i = ev j
        · rw [hsame]
          ring
        · have hz' := dot_eigen_distinct hL (v i) (v j) _ _ hEi hEj hsame
          simp [c,hz']
      unfold L'
      rw [deflate_act, hz, mul_zero, sub_zero, heig]
    have hrest := IH L' hL' w hI hW
    have henergy : energy L' = energy L - (ev i)^2 :=
      energy_deflate L (ev i) (v i) hEi hd
    rw [henergy] at hrest
    rw [Finset.sum_insert hi]
    linarith

/-- The action respects finite linear combinations. -/
lemma act_comb {L : κ → κ → ℚ} {s : Finset ι} (c : ι → ℚ)
    (v : ι → κ → ℚ) (x : κ) :
    act L (fun y => ∑ i ∈ s, c i*v i y) x =
      ∑ i ∈ s, c i*act L (v i) x := by
  classical
  unfold act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma act_add (L : κ → κ → ℚ) (u v : κ → ℚ) (x : κ) :
    act L (fun y => u y+v y) x = act L u x+act L v x := by
  classical
  unfold act
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

end Frob
end BorgCross
