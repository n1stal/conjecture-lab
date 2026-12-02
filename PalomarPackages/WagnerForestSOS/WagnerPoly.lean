module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

def forest (cycle:Finset E→Prop) (A:Finset E) : Prop :=
  ∀ C, cycle C → ¬ C ⊆ A

instance forestDecidable (cycle:Finset E→Prop) [DecidablePred cycle] :
    DecidablePred (forest cycle) := fun _ => Fintype.decidableForallFintype

def efAvoid (e f:E) : Finset E := (univ.erase e).erase f

def aCycle (cycle:Finset E→Prop) (e f:E) (S A C:Finset E) : Prop :=
  A ⊆ efAvoid e f ∧ forest cycle A ∧ cycle C ∧
  insert e (insert f S) ⊆ C ∧ C ⊆ insert e (insert f A) ∧
  (∀ C', cycle C' → C' ⊆ insert e (insert f A) → C'=C)

instance aCycleDecidable (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (S A:Finset E) : DecidablePred (aCycle cycle e f S A) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

noncomputable def expo (A:Finset E) : E→₀ℕ := Finsupp.indicator A fun _ _ => 1

omit [Fintype E] in
@[simp] theorem expo_apply (A:Finset E)(x:E) :
    expo A x = if x∈A then 1 else 0 := by simp [expo,Finsupp.indicator_apply]

noncomputable def expOD (O D:Finset E) : E→₀ℕ := expo O + expo D + expo D

def fval (cycle:Finset E→Prop) [DecidablePred cycle] (A:Finset E) : ℤ :=
    if forest cycle A then 1 else 0

noncomputable def forestPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) (T:Finset E) :
    MvPolynomial E ℤ :=
  ∑ A∈(efAvoid e f).powerset, monomial (expo A) (fval cycle (A∪T))

noncomputable def rayleigh (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) : MvPolynomial E ℤ :=
  forestPoly cycle e f {e} * forestPoly cycle e f {f} -
  forestPoly cycle e f ∅ * forestPoly cycle e f {e,f}

def avalue (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) (S A C:Finset E) : ℤ :=
  if aCycle cycle e f S A C then c S C else 0

noncomputable def innerPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) (S:Finset E) : MvPolynomial E ℤ :=
  ∑ A∈(efAvoid e f).powerset, ∑ C:Finset E,
    monomial (expo (A\S)) (avalue cycle e f c S A C)

noncomputable def sosPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) : MvPolynomial E ℤ :=
  ∑ S∈(efAvoid e f).powerset, monomial (expo S) 1 * innerPoly cycle e f c S ^ 2

def coeffL (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) (O D:Finset E) : ℤ :=
  ∑ A∈O.powerset, (fval cycle (insert e (A∪D)) *
      fval cycle (insert f ((O\A)∪D)) -
    fval cycle (A∪D) *
      fval cycle (insert e (insert f ((O\A)∪D))))

def coeffR (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) (O D:Finset E) : ℤ :=
  ∑ S∈O.powerset, ∑ A∈(O\S).powerset, ∑ C:Finset E, ∑ C':Finset E,
    avalue cycle e f c S (A∪D∪S) C *
    avalue cycle e f c S (((O\S)\A)∪D∪S) C'

end Wagner
