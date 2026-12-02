module
public import CapeDemazure
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CapeZemel
noncomputable section
open scoped BigOperators

def localKernel (a b c d : ℕ) : ℤ :=
  match c,d with
  | 0,0 => if a=0 ∧ b=0 then 1 else 0
  | 0,1 | 1,0 => if a=1 ∧ b=0 then 1 else 0
  | 0,2 | 2,0 => if a=2 ∧ b=0 then 1 else 0
  | 1,1 => (if a=1 ∧ b=1 then 1 else 0) +
      (if a=2 ∧ b=0 then 1 else 0) - (if a=0 ∧ b=2 then 1 else 0)
  | 1,2 | 2,1 => if a=2 ∧ b=1 then 1 else 0
  | 2,2 => if a=2 ∧ b=2 then 1 else 0
  | _,_ => 0

/-- The finite local coefficient table used by demazureStep is exactly the
isobaric divided difference on quadratic-content monomials, without
division or any nonzero denominator assumption. -/
theorem localKernel_factor {R : Type*} [CommRing R] (x y : R)
    (a b : ℕ) (ha : a≤2) (hb : b≤2) :
    (x-y)*(∑ c∈Finset.range 3,∑ d∈Finset.range 3,
      (localKernel a b c d:R)*x^c*y^d) =
      x^(a+1)*y^b - x^b*y^(a+1) := by
  have ha' : a=0 ∨ a=1 ∨ a=2 := by omega
  have hb' : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
    simp [Finset.sum_range_succ,localKernel] <;> ring

theorem demazureStep_local_sum {n : ℕ} {i j : Fin n} (hij : i≠j)
    (f : (Fin n→ℕ)→ℤ) (η : Fin n→ℕ) (hi : η i≤2) (hj : η j≤2) :
    demazureStep i j f η =
      ∑ a∈Finset.range 3,∑ b∈Finset.range 3,
        localKernel a b (η i) (η j) * f (replaceTwo η i j a b) := by
  have ha : η i=0 ∨ η i=1 ∨ η i=2 := by omega
  have hb : η j=0 ∨ η j=1 ∨ η j=2 := by omega
  have hs := replaceTwo_self hij η
  rcases ha with h1|h1|h1 <;> rcases hb with h2|h2|h2 <;>
    rw [h1,h2] at hs <;>
    simp [demazureStep,Finset.sum_range_succ,localKernel,h1,h2,hs] ; ring

end
end CapeZemel
#print axioms CapeZemel.localKernel_factor
#print axioms CapeZemel.demazureStep_local_sum
