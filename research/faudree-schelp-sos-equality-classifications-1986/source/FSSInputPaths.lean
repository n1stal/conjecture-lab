module
public import FSSBase
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- Two points of a dependent finite product agree off the designated input. -/
def SameOff {ι : Type*} {Q : ι → Type*} (x y : ∀ i,Q i) (i : ι) : Prop :=
  ∀ j, j ≠ i → x j = y j

def patch {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    (x y : ∀ i,Q i) (S : Finset ι) : ∀ i,Q i :=
  fun j => if j ∈ S then y j else x j

@[simp] theorem patch_empty {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    (x y : ∀ i,Q i) : patch x y ∅ = x := by
  funext j
  simp [patch]

@[simp] theorem patch_univ {ι : Type*} [DecidableEq ι] [Fintype ι] {Q : ι → Type*}
    (x y : ∀ i,Q i) : patch x y univ = y := by
  funext j
  simp [patch]

theorem patch_insert_sameOff {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    (x y : ∀ i,Q i) (S : Finset ι) (i : ι) :
    SameOff (patch x y S) (patch x y (insert i S)) i := by
  intro j hj
  simp [patch,hj]

theorem patch_sameOff {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    {x x' : ∀ i,Q i} {i : ι} (h : SameOff x x' i)
    (y : ∀ i,Q i) (S : Finset ι) :
    SameOff (patch x y S) (patch x' y S) i := by
  intro j hj
  by_cases hmem : j∈S
  · simp [patch,hmem]
  · simp [patch,hmem,h j hj]

/-- Every predicate preserved by updates of S is preserved by patching S. -/
theorem patch_preserves {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    (P : (∀ i,Q i) → Prop) (x y : ∀ i,Q i) (S : Finset ι)
    (hP : P x) (hlocal : ∀ i∈S, ∀ u v, SameOff u v i → P u → P v) :
    P (patch x y S) := by
  induction S using Finset.induction_on with
  | empty => simpa using hP
  | @insert i S hi ih =>
      apply hlocal i (mem_insert_self _ _) _ _ (patch_insert_sameOff x y S i)
      apply ih
      intro j hj u v huv hu
      exact hlocal j (mem_insert_of_mem hj) u v huv hu

/-- Local coordinate invariance implies global dependence only on the named inputs. -/
theorem depends_only {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} {β : Type*} (f : (∀ i,Q i) → β) (E : Finset ι)
    (hlocal : ∀ i∉E, ∀ x y, SameOff x y i → f x = f y)
    {x y : ∀ i,Q i} (hxy : ∀ i∈E,x i=y i) : f x=f y := by
  classical
  have hp : f (patch x y (univ \ E)) = f x := by
    apply patch_preserves (fun z => f z = f x) x y (univ \ E) rfl
    intro i hi u v huv hu
    rw [← hlocal i (mem_sdiff.mp hi).2 u v huv,hu]
  have heq : patch x y (univ \ E) = y := by
    funext i
    by_cases hi : i∈E
    · simp [patch,hi,hxy i hi]
    · simp [patch,hi]
  simpa [heq] using hp.symm

end FSS1986
