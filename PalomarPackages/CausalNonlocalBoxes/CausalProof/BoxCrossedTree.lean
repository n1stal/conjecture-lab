module

public import CausalProof.ResourceTree
public import CausalProof.BoxPermutation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Erase

@[expose] public section

/-! Source-only companion: arbitrary finite adaptive/crossed query orders.
This reuses the exact local tree datatype of the nonlocality project, rather
than creating a different abstract pairing model. A query carries its actual
unused resource label and valid outputs carry that label's own finite alphabet.
Invalid tagged branches are unreachable and impose no requirement.
No resource can be used twice on one local branch. -/
namespace SameOrderBox.Crossed
open scoped BigOperators
open FiniteQuantumNoUnit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {L : Type} [DecidableEq L] (d : L → ℕ)

abbrev Digits := (i : L) → ZMod (d i)
abbrev Tagged := Σ i : L, ZMod (d i)
abbrev Tree (e : ℕ) := LocalTree L Bool (Tagged d) (ZMod e)

/-- Every visited query label is unused, on every physically allowed branch. -/
def WellFormed {e : ℕ} (R : Finset L) : Tree d e → Prop
  | .leaf _ => True
  | .query r _ children =>
      r ∈ R ∧ ∀ z : ZMod (d r), WellFormed (R.erase r) (children ⟨r,z⟩)

/-- Complete labelled inputs, determined by the chronological local queries.
Every unused label is padded by input zero after the local output is fixed. -/
def inputVec {e : ℕ} (t : Tree d e) (a : Digits d) : L → Bool :=
  match t with
  | .leaf _ => fun _ => false
  | .query r x children =>
    Function.update (inputVec (children ⟨r,a r⟩) a) r x

def outputVec {e : ℕ} (t : Tree d e) (a : Digits d) : ZMod e :=
  match t with
  | .leaf o => o
  | .query r _ children => outputVec (children ⟨r,a r⟩) a

theorem inputVec_outside {e : ℕ} (t : Tree d e) (R : Finset L)
    (ht : WellFormed d R t) (a : Digits d) (i : L) (hi : i ∉ R) :
    inputVec d t a i=false := by
  induction t generalizing R with
  | leaf o => rfl
  | query r x children ih =>
    rcases ht with ⟨hr,hc⟩
    have hir : i≠r := by rintro rfl; exact hi hr
    rw [inputVec,Function.update_of_ne hir]
    exact ih ⟨r,a r⟩ (R.erase r) (hc _) (fun hm=>hi (Finset.mem_of_mem_erase hm))

/-- Only outcomes on the remaining available labels can influence the
future local input vector. In particular a previously read coordinate
can be restored to its dummy value during an inverse reconstruction. -/
theorem inputVec_congr {e : ℕ} (t : Tree d e) (R : Finset L)
    (ht : WellFormed d R t) (a b : Digits d)
    (hab : ∀ i∈R,a i=b i) :
    inputVec d t a = inputVec d t b := by
  induction t generalizing R with
  | leaf o => rfl
  | query r x children ih =>
    rcases ht with ⟨hr,hc⟩
    have h : a r=b r := hab r hr
    simp only [inputVec,h]
    rw [ih ⟨r,b r⟩ (R.erase r) (hc _) (fun i hi => hab i (Finset.mem_of_mem_erase hi))]

theorem outputVec_congr {e : ℕ} (t : Tree d e) (R : Finset L)
    (ht : WellFormed d R t) (a b : Digits d)
    (hab : ∀ i∈R,a i=b i) :
    outputVec d t a=outputVec d t b := by
  induction t generalizing R with
  | leaf o => rfl
  | query r x children ih =>
    rcases ht with ⟨hr,hc⟩
    simp only [outputVec,hab r hr]
    exact ih ⟨r,b r⟩ (R.erase r) (hc _) (fun i hi => hab i (Finset.mem_of_mem_erase hi))

/-- Plus reconstructs Bob's digit given Alice's; minus reconstructs Alice's
given Bob's. The remote inputs are already determined by the labelled
remote transcript. The local input is chosen before the local output. -/
def signedValue (plus : Bool) (i : L) (base : ZMod (d i))
    (remote own : Bool) : ZMod (d i) :=
  if plus then base + FiniteBoxPermutation.shift remote own (d i)
  else base - FiniteBoxPermutation.shift remote own (d i)

/-- Follow the actual local adaptive labelled decision tree. The next
query label may depend arbitrarily on previously read outcomes.
Unused coordinates retain the base digit because their padded input is 0. -/
def translated {e : ℕ} (plus : Bool) (t : Tree d e)
    (base : Digits d) (remote : L → Bool) : Digits d :=
  match t with
  | .leaf _ => base
  | .query r x children =>
    let z := signedValue d plus r (base r) (remote r) x
    Function.update (translated plus (children ⟨r,z⟩) base remote) r z

theorem signedValue_false (plus : Bool) (i : L) (a : ZMod (d i)) (r : Bool) :
    signedValue d plus i a r false=a := by
  cases plus <;> cases r <;> simp [signedValue,FiniteBoxPermutation.shift]

/-- The reconstructed labelled outcomes satisfy the literal box equations
using the inputs on the actual visited local decision-tree path. -/
theorem translated_relation {e : ℕ} (plus : Bool) (t : Tree d e)
    (R : Finset L) (ht : WellFormed d R t) (base : Digits d) (remote : L→Bool) :
    ∀ i, translated d plus t base remote i =
      signedValue d plus i (base i) (remote i)
        (inputVec d t (translated d plus t base remote) i) := by
  induction t generalizing R with
  | leaf o =>
    intro i
    simp only [translated,inputVec,signedValue_false]
  | query r x children ih =>
    rcases ht with ⟨hr,hc⟩
    let z := signedValue d plus r (base r) (remote r) x
    let tail := translated d plus (children ⟨r,z⟩) base remote
    let u := Function.update tail r z
    have hur : u r=z := Function.update_self _ _ _
    have ha : ∀ i ∈ R.erase r,u i=tail i := by
      intro i hi
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hv := inputVec_congr d (children ⟨r,z⟩) (R.erase r) (hc z) u tail ha
    intro i
    change u i = signedValue d plus i (base i) (remote i)
      (Function.update (inputVec d (children ⟨r,u r⟩) u) r x i)
    rw [hur]
    by_cases hi : i=r
    · subst i
      rw [hur,Function.update_self]
    · rw [Function.update_of_ne hi,hv]
      change Function.update tail r z i = _
      rw [Function.update_of_ne hi]
      exact ih ⟨r,z⟩ (R.erase r) (hc z) i

/-- Uniqueness of the actual reconstruction; the previous queried bit is
restored to its base value before applying the induction hypothesis to
the remaining subtree. This is where distinct-use is essential. -/
theorem translated_unique {e : ℕ} (plus : Bool) (t : Tree d e)
    (R : Finset L) (ht : WellFormed d R t) (base : Digits d) (remote : L→Bool)
    (v : Digits d)
    (hv : ∀ i, v i = signedValue d plus i (base i) (remote i) (inputVec d t v i)) :
    v=translated d plus t base remote := by
  induction t generalizing R v with
  | leaf o =>
    funext i
    simpa only [inputVec,signedValue_false,translated] using hv i
  | query r x children ih =>
    rcases ht with ⟨hr,hc⟩
    let z := signedValue d plus r (base r) (remote r) x
    have hvr : v r=z := by
      simpa only [inputVec,Function.update_self,z] using hv r
    let w := Function.update v r (base r)
    have hwv : ∀ i ∈ R.erase r,w i=v i := by
      intro i hi
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hvec := inputVec_congr d (children ⟨r,z⟩) (R.erase r) (hc z) w v hwv
    have hw : ∀ i, w i=signedValue d plus i (base i) (remote i)
        (inputVec d (children ⟨r,z⟩) w i) := by
      intro i
      by_cases hi : i=r
      · subst i
        have ho := inputVec_outside d (children ⟨r,z⟩) (R.erase r) (hc z) w r
          (by simp)
        rw [ho,signedValue_false]
        exact Function.update_self _ _ _
      · have hvi := hv i
        change v i=signedValue d plus i (base i) (remote i)
          (Function.update (inputVec d (children ⟨r,v r⟩) v) r x i) at hvi
        rw [hvr,Function.update_of_ne hi] at hvi
        rw [hvec]
        change Function.update v r (base r) i=_
        rw [Function.update_of_ne hi]
        exact hvi
    have ht' := ih ⟨r,z⟩ (R.erase r) (hc z) w hw
    funext i
    change v i=Function.update (translated d plus (children ⟨r,z⟩) base remote) r z i
    rw [←ht']
    by_cases hi : i=r
    · subst i
      simpa only [Function.update_self] using hvr
    · rw [Function.update_of_ne hi]
      exact (Function.update_of_ne hi _ _).symm

variable [Fintype L]

/-- Finite actual local labelled trees; neither common order nor a shared
query schedule is required. Every physical branch queries each label at
most once. A party can stop early and ignore padded suffix labels. -/
structure Protocol (e : ℕ) where
  alice : Bool → Tree d e
  bob : Bool → Tree d e
  alice_wf : ∀ x, WellFormed d Finset.univ (alice x)
  bob_wf : ∀ y, WellFormed d Finset.univ (bob y)

variable {d} {e : ℕ}

def forward (P : Protocol d e) (x y : Bool) (a : Digits d) : Digits d :=
  translated d true (P.bob y) a (inputVec d (P.alice x) a)

def backward (P : Protocol d e) (x y : Bool) (b : Digits d) : Digits d :=
  translated d false (P.alice x) b (inputVec d (P.bob y) b)

theorem shift_comm (u v : Bool) (k : ℕ) :
    FiniteBoxPermutation.shift u v k=FiniteBoxPermutation.shift v u k := by
  cases u <;> cases v <;> rfl

/-- The actual complete paired transcript obeys the independent resource
support equation for every individual label. -/
theorem forward_relation (P : Protocol d e) (x y : Bool) (a : Digits d) (i : L) :
    forward P x y a i=a i+FiniteBoxPermutation.shift
      (inputVec d (P.alice x) a i)
      (inputVec d (P.bob y) (forward P x y a) i) (d i) := by
  exact translated_relation d true (P.bob y) _ (P.bob_wf y) a _ i

theorem backward_relation (P : Protocol d e) (x y : Bool) (b : Digits d) (i : L) :
    backward P x y b i=b i-FiniteBoxPermutation.shift
      (inputVec d (P.bob y) b i)
      (inputVec d (P.alice x) (backward P x y b) i) (d i) := by
  exact translated_relation d false (P.alice x) _ (P.alice_wf x) b _ i

theorem backward_forward (P : Protocol d e) (x y : Bool) (a : Digits d) :
    backward P x y (forward P x y a)=a := by
  symm
  apply translated_unique d false (P.alice x) _ (P.alice_wf x) _ _
  intro i
  change a i=forward P x y a i-FiniteBoxPermutation.shift
    (inputVec d (P.bob y) (forward P x y a) i) (inputVec d (P.alice x) a i) (d i)
  rw [forward_relation,shift_comm (inputVec d (P.bob y) (forward P x y a) i)
    (inputVec d (P.alice x) a i),add_sub_cancel_right]

theorem forward_backward (P : Protocol d e) (x y : Bool) (b : Digits d) :
    forward P x y (backward P x y b)=b := by
  symm
  apply translated_unique d true (P.bob y) _ (P.bob_wf y) _ _
  intro i
  change b i=backward P x y b i+FiniteBoxPermutation.shift
    (inputVec d (P.alice x) (backward P x y b) i) (inputVec d (P.bob y) b i) (d i)
  rw [backward_relation,shift_comm (inputVec d (P.alice x) (backward P x y b) i)
    (inputVec d (P.bob y) b i),sub_add_cancel]

/-- Complete labeled transcripts are a bijective uniform pairing for every
external input pair. This handles genuinely crossed/adaptive finite order,
not a common-order proxy. -/
def paired (P : Protocol d e) (x y : Bool) : Digits d ≃ Digits d where
  toFun := forward P x y
  invFun := backward P x y
  left_inv := backward_forward P x y
  right_inv := forward_backward P x y

def abstractWiring (P : Protocol d e) : FiniteBoxPermutation.Wiring (Digits d) e where
  map := paired P
  alice x a := outputVec d (P.alice x) a
  bob y b := outputVec d (P.bob y) b

def Perfect (P : Protocol d e) : Prop :=
  ∀ x y a, outputVec d (P.bob y) (forward P x y a) =
    outputVec d (P.alice x) a + FiniteBoxPermutation.shift x y e

variable [∀ i,NeZero (d i)] [NeZero e]

theorem digit_card : Fintype.card (Digits d)=∏ i,d i := by
  simp [Digits,Fintype.card_pi,ZMod.card]

/-- Any finite exact crossed/adaptive wiring of distinct labeled resources
requires divisibility of the genuine product of their alphabet sizes. -/
theorem perfect_dvd_product (P : Protocol d e) (hP : Perfect P) :
    e∣∏ i,d i := by
  have h := FiniteBoxPermutation.perfect_dvd_card (abstractWiring P) hP
  rwa [digit_card] at h

noncomputable def averageSupportError (P : Protocol d e) : ℚ :=
  FiniteBoxPermutation.averageSupportError (abstractWiring P)

theorem finite_crossed_error_lower (P : Protocol d e) (h : ¬e∣∏ i,d i) :
    1/(4*((∏ i,d i : ℕ):ℚ)) ≤ averageSupportError P := by
  have hc : ¬e∣Fintype.card (Digits d) := by rwa [digit_card]
  have ht := FiniteBoxPermutation.average_support_error_lower (abstractWiring P) hc
  simpa only [averageSupportError,digit_card] using ht

#print axioms forward_relation
#print axioms paired
#print axioms perfect_dvd_product
#print axioms finite_crossed_error_lower
end SameOrderBox.Crossed

