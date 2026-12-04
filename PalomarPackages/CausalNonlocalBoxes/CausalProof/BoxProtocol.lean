module

public import CausalProof.BoxShift
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Image

@[expose] public section


/-! Actual same-order local input selection, uniform resource transcripts,
stable local stopping and cumulative cylinder probabilities. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SameOrderBox

abbrev Inputs (d : ℕ → ℕ) := Bool → (n : ℕ) → History d n → Bool

def bitProduct (x y : Bool) (e : ℕ) : ZMod e := if x && y then 1 else 0

structure LocalStrategy (d : ℕ → ℕ) (e : ℕ) where
  input : Inputs d
  output : Bool → (n : ℕ) → History d n → Option (ZMod e)
  stable : ∀ (x : Bool) {n m} {a : History d n} {b : History d m} {v : ZMod e},
    Extends d n m a b → output x n a = some v → output x m b = some v

structure Protocol (d : ℕ → ℕ) (e : ℕ) where
  alice : LocalStrategy d e
  bob : LocalStrategy d e

/-- Recursive physical wiring: on the next genuine d_n-box, Alice supplies
her input based on Alice's previous outcomes and Bob supplies his based
on Bob's previous outcomes. Alice's new digit is uniform and Bob's is
its translation by the product of the chosen binary inputs. -/
def wire (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool) :
    (n : ℕ) → Shift d n
  | 0 => ()
  | n+1 => let T := wire d f g x y n
    (T, fun a => bitProduct (f x n a) (g y n (run d T a)) (d n))

def wiring (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool) : PrefixShift d where
  map := wire d f g x y
  compatible := by intro n a z; rfl

def protocolMap {d : ℕ → ℕ} {e : ℕ} (P : Protocol d e) (x y : Bool) :
    PrefixShift d := wiring d P.alice.input P.bob.input x y

@[simp] theorem wire_step (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool)
    (n : ℕ) (a : History d n) (z : ZMod (d n)) :
    (wiring d f g x y).apply (n+1) (a,z) =
    ((wiring d f g x y).apply n a,
      z + bitProduct (f x n a) (g y n ((wiring d f g x y).apply n a)) (d n)) := rfl

/-- On every finite prefix, the Bob transcript is uniform because the
physical coupling above is a bijection of the full resource history. -/
def wiringEquiv (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool) (n : ℕ) :
    History d n ≃ History d n := shiftEquiv d (wire d f g x y n)

variable {d : ℕ → ℕ} {e : ℕ}

def Halt (S : LocalStrategy d e) (x : Bool) (n : ℕ) (a : History d n) : Prop :=
  ∃ v, S.output x n a = some v

theorem halt_persistent (S : LocalStrategy d e) (x : Bool) {n m : ℕ}
    {a : History d n} {b : History d m} (he : Extends d n m a b)
    (h : Halt S x n a) : Halt S x m b := by
  rcases h with ⟨v,hv⟩
  exact ⟨v,S.stable x he hv⟩

/-- Dense local halting means every finite history admits some extension
on which a local output has been determined. -/
def DenseHalt (S : LocalStrategy d e) : Prop :=
  ∀ x n (a : History d n), ∃ (m : ℕ) (b : History d m),
    Extends d n m a b ∧ Halt S x m b

def PrefixSupport (P : Protocol d e) : Prop :=
  ∀ x y n (a : History d n) (v w : ZMod e),
    P.alice.output x n a = some v →
    P.bob.output y n ((protocolMap P x y).apply n a) = some w →
    w = v + bitProduct x y e

variable [∀ j, NeZero (d j)]

noncomputable def haltSet (S : LocalStrategy d e) (x : Bool) (n : ℕ) :
    Finset (History d n) := by
  classical
  exact Finset.univ.filter (fun a => Halt S x n a)

noncomputable def haltMass (S : LocalStrategy d e) (x : Bool) (n : ℕ) : ℚ :=
  ((haltSet S x n).card : ℚ) / (capacity d n : ℚ)

/-- Almost-sure finite stopping expressed by cumulative probabilities
of actual finite prefix cylinder events. The quantifier m≥n gives the
usual limit-one definition without introducing infinite-measure machinery. -/
def AlmostSure (S : LocalStrategy d e) : Prop :=
  ∀ x n (ε : ℚ), 0 < ε → ∃ m, n ≤ m ∧ 1-ε < haltMass S x m

/-- Every cylinder of length n has positive uniform mass 1/D_n; we prove
the needed assertion using an explicit injection of all literal suffixes. -/
theorem almostSure_dense (S : LocalStrategy d e) (hS : AlmostSure S) :
    DenseHalt S := by
  classical
  intro x n a
  by_contra hn
  let D : ℚ := capacity d n
  have hD : 0 < D := by dsimp [D]; exact_mod_cast capacity_pos d n
  obtain ⟨m,hm,hmass⟩ := hS x n (1/D) (one_div_pos.mpr hD)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  let H := haltSet S x (n+k)
  let Q : ℚ := capacity (fun j => d (n+j)) k
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast capacity_pos (fun j => d (n+j)) k
  let V : Finset (History d (n+k)) :=
    Finset.univ.map (appendEmbedding d a k)
  have hV : V.card = capacity (fun j => d (n+j)) k := by
    simp [V, Finset.card_map]
  have hdis : Disjoint H V := by
    apply Finset.disjoint_left.mpr
    intro b hb hv
    obtain ⟨u,_,he⟩ := Finset.mem_map.mp hv
    change append d a k u = b at he
    subst b
    have hh : Halt S x (n+k) (append d a k u) :=
      (Finset.mem_filter.mp hb).2
    exact hn ⟨n+k,append d a k u,append_extends d a k u,hh⟩
  have hc := Finset.card_le_card (Finset.subset_univ (H∪V))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_univ, history_card, hV,
    capacity_append] at hc
  have hcR : (H.card : ℚ) + Q ≤ D*Q := by
    dsimp [D,Q]
    exact_mod_cast hc
  have hbound : ((H.card : ℚ)/(D*Q)) ≤ 1-1/D := by
    apply (div_le_iff₀ (mul_pos hD hQ)).2
    have he : (1-1/D)*(D*Q)=D*Q-Q := by
      rw [sub_mul]
      have hh : (1/D)*(D*Q)=Q := by
        rw [← mul_assoc, one_div_mul_cancel hD.ne', one_mul]
      rw [hh, one_mul]
    rw [he]
    linarith only [hcR]
  change 1-1/D < ((H.card : ℚ)/(capacity d (n+k) : ℚ)) at hmass
  rw [capacity_append, Nat.cast_mul] at hmass
  exact (not_lt_of_ge hbound) hmass

/-- The exact accumulated probability of joint output (v,w) at length n.
These are increasing cylinder events for stable stopping rules. -/
noncomputable def pairSet (P : Protocol d e) (x y : Bool) (n : ℕ)
    (v w : ZMod e) : Finset (History d n) := by
  classical
  exact Finset.univ.filter (fun a =>
    P.alice.output x n a = some v ∧
      P.bob.output y n ((protocolMap P x y).apply n a) = some w)

noncomputable def pairMass (P : Protocol d e) (x y : Bool) (n : ℕ)
    (v w : ZMod e) : ℚ :=
  ((pairSet P x y n v w).card : ℚ) / (capacity d n : ℚ)

def targetMass (e : ℕ) (x y : Bool) (v w : ZMod e) : ℚ :=
  if w=v+bitProduct x y e then 1/(e:ℚ) else 0

/-- Literal exact target distribution on the two finite output alphabets:
the limiting cumulative cylinder mass of every output pair has the
standard e-box value. The conditions say exactly that its supremum is
the indicated rational number. -/
def ExactTarget (P : Protocol d e) : Prop :=
  AlmostSure P.alice ∧ AlmostSure P.bob ∧
  ∀ x y v w,
    (∀ n, pairMass P x y n v w ≤ targetMass e x y v w) ∧
    (∀ ε : ℚ, 0<ε → ∃ n, targetMass e x y v w-ε < pairMass P x y n v w)

theorem exactTarget_support (P : Protocol d e) (h : ExactTarget P) :
    PrefixSupport P := by
  classical
  intro x y n a v w ha hb
  by_contra hn
  have hmem : a ∈ pairSet P x y n v w := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩
  have hc : 0 < (pairSet P x y n v w).card :=
    Finset.card_pos.mpr ⟨a,hmem⟩
  have hcR : (0:ℚ)<(pairSet P x y n v w).card := by exact_mod_cast hc
  have hD : (0:ℚ)<capacity d n := by exact_mod_cast capacity_pos d n
  have hp : 0 < pairMass P x y n v w := div_pos hcR hD
  have hu := (h.2.2 x y v w).1 n
  rw [targetMass, ite_eq_right hn] at hu
  exact (not_lt_of_ge hu) hp

#print axioms almostSure_dense
#print axioms exactTarget_support
end SameOrderBox
