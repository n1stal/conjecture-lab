module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section


/-! Literal local resource histories in one fixed common causal order.
A height-n history is a finite product of the first n resource alphabets. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SameOrderBox

@[reducible] def History (d : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => History d n × ZMod (d n)

def capacity (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => capacity d n * d n

@[simp] theorem capacity_zero (d : ℕ → ℕ) : capacity d 0 = 1 := rfl
@[simp] theorem capacity_succ (d : ℕ → ℕ) (n : ℕ) :
    capacity d (n+1) = capacity d n * d n := rfl

instance historyDecEq (d : ℕ → ℕ) (n : ℕ) : DecidableEq (History d n) := by
  induction n with
  | zero => change DecidableEq Unit; infer_instance
  | succ n ih =>
    letI := ih
    change DecidableEq (History d n × ZMod (d n))
    infer_instance

noncomputable instance historyFintype (d : ℕ → ℕ) [∀ j, NeZero (d j)]
    (n : ℕ) : Fintype (History d n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (History d n × ZMod (d n))
    infer_instance

@[simp] theorem history_card (d : ℕ → ℕ) [∀ j, NeZero (d j)] (n : ℕ) :
    Fintype.card (History d n) = capacity d n := by
  induction n with
  | zero => change Fintype.card Unit = 1; simp
  | succ n ih =>
    change Fintype.card (History d n × ZMod (d n)) = capacity d n * d n
    rw [Fintype.card_prod, ih, ZMod.card]

theorem capacity_pos (d : ℕ → ℕ) [∀ j, NeZero (d j)] (n : ℕ) :
    0 < capacity d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capacity_succ]
    exact Nat.mul_pos ih (Nat.pos_of_ne_zero (NeZero.ne (d n)))

/-- A finite history extended solely by appending later actual outputs. -/
inductive Extends (d : ℕ → ℕ) : (n m : ℕ) → History d n → History d m → Prop
  | refl {n} (a : History d n) : Extends d n n a a
  | step {n m} {a : History d n} {b : History d m}
      (h : Extends d n m a b) (z : ZMod (d m)) :
      Extends d n (m+1) a (b,z)

theorem extends_length {d : ℕ → ℕ} {n m : ℕ} {a : History d n}
    {b : History d m} (h : Extends d n m a b) : n ≤ m := by
  induction h with
  | refl => exact le_rfl
  | step h z ih => exact ih.trans (Nat.le_succ _)

theorem extends_trans {d : ℕ → ℕ} {n m k : ℕ}
    {a : History d n} {b : History d m} {c : History d k}
    (ab : Extends d n m a b) (bc : Extends d m k b c) :
    Extends d n k a c := by
  induction bc with
  | refl => exact ab
  | step h z ih => exact .step (ih ab) z

/-- Append a literal suffix of consecutive resource outcomes. -/
def append (d : ℕ → ℕ) {n : ℕ} (a : History d n) :
    (k : ℕ) → History (fun j => d (n+j)) k → History d (n+k)
  | 0, _ => a
  | k+1, b => (append d a k b.1, b.2)

theorem append_extends (d : ℕ → ℕ) {n : ℕ} (a : History d n) (k : ℕ)
    (b : History (fun j => d (n+j)) k) :
    Extends d n (n+k) a (append d a k b) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    change Extends d n (n+k+1) a (append d a k b.1,b.2)
    exact .step (ih b.1) b.2

theorem append_injective (d : ℕ → ℕ) {n : ℕ} (a : History d n) (k : ℕ) :
    Function.Injective (append d a k) := by
  induction k with
  | zero => intro x y _; cases x; cases y; rfl
  | succ k ih =>
    intro x y h
    rcases x with ⟨x,z⟩
    rcases y with ⟨y,w⟩
    change (append d a k x,z) = (append d a k y,w) at h
    injection h with h1 h2
    rw [ih h1,h2]

def appendEmbedding (d : ℕ → ℕ) {n : ℕ} (a : History d n) (k : ℕ) :
    History (fun j => d (n+j)) k ↪ History d (n+k) :=
  ⟨append d a k, append_injective d a k⟩

theorem capacity_append (d : ℕ → ℕ) (n k : ℕ) :
    capacity d (n+k) = capacity d n * capacity (fun j => d (n+j)) k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.add_succ, capacity_succ, ih, mul_assoc]

/-- Split any history into its actual initial segment and suffix. -/
def splitHistory (d : ℕ → ℕ) (n : ℕ) :
    (k : ℕ) → History d (n+k) →
      History d n × History (fun j => d (n+j)) k
  | 0, a => (a,())
  | k+1, a =>
    let u := splitHistory d n k a.1
    (u.1,(u.2,a.2))

theorem split_append (d : ℕ → ℕ) (n k : ℕ)
    (a : History d n) (b : History (fun j => d (n+j)) k) :
    splitHistory d n k (append d a k b)=(a,b) := by
  induction k with
  | zero => cases b;rfl
  | succ k ih =>
    rcases b with ⟨b,z⟩
    change ((splitHistory d n k (append d a k b)).1,
      ((splitHistory d n k (append d a k b)).2,z))=(a,(b,z))
    rw [ih]

theorem append_split (d : ℕ → ℕ) (n k : ℕ) (a : History d (n+k)) :
    append d (splitHistory d n k a).1 k (splitHistory d n k a).2=a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases a with ⟨a,z⟩
    change (append d (splitHistory d n k a).1 k
      (splitHistory d n k a).2,z)=(a,z)
    rw [ih]

def appendEquiv (d : ℕ → ℕ) (n k : ℕ) :
    History d n × History (fun j => d (n+j)) k ≃ History d (n+k) where
  toFun a := append d a.1 k a.2
  invFun := splitHistory d n k
  left_inv a := by rcases a with ⟨a,b⟩;exact split_append d n k a b
  right_inv := append_split d n k

/-- Restrict a literal finite history to an earlier length. -/
def restrict (d : ℕ → ℕ) (n : ℕ) :
    (m : ℕ) → n ≤ m → History d m → History d n
  | 0, hm, a => (Nat.eq_zero_of_le_zero hm).symm ▸ a
  | m+1, hm, a =>
    if h : n = m+1 then h.symm ▸ a else
      restrict d n m (by omega) a.1

theorem restrict_same (d : ℕ → ℕ) (n : ℕ) (a : History d n) :
    restrict d n n le_rfl a = a := by
  cases n <;> simp [restrict]

theorem restrict_step (d : ℕ → ℕ) {n m : ℕ} (h : n ≤ m)
    (a : History d m) (z : ZMod (d m)) :
    restrict d n (m+1) (h.trans (Nat.le_succ _)) (a,z) =
      restrict d n m h a := by
  simp only [restrict, dite_eq_right (show n ≠ m+1 by omega)]

theorem restrict_of_extends {d : ℕ → ℕ} {n m : ℕ} {a : History d n}
    {b : History d m} (h : Extends d n m a b) :
    restrict d n m (extends_length h) b = a := by
  induction h with
  | refl => exact restrict_same _ _ _
  | step h z ih => rw [restrict_step d (extends_length h), ih]

theorem restrict_extends (d : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) (a : History d m) :
    Extends d n m (restrict d n m h a) a := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    rw [restrict_same]
    exact .refl _
  | succ m ih =>
    by_cases he : n = m+1
    · subst n
      rw [restrict_same]
      exact .refl _
    · have h' : n ≤ m := by omega
      change Extends d n (m+1) (restrict d n (m+1) _ (a.1,a.2)) (a.1,a.2)
      rw [restrict_step d h']
      exact .step (ih h' a.1) a.2

theorem restrict_through_extends {d : ℕ → ℕ} {n m l : ℕ} (h : n ≤ m)
    {a : History d m} {b : History d l} (e : Extends d m l a b) :
    restrict d n l (h.trans (extends_length e)) b = restrict d n m h a := by
  have he := extends_trans (restrict_extends d h a) e
  exact restrict_of_extends he

end SameOrderBox
