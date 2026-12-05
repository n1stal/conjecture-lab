module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
Literal finite Boolean functions on a nonempty-block partition:
the complete ground is the disjoint sigma type of the block coordinate types.
An explicit head in each block witnesses nonemptiness.
No binary-agreement property is replaced by a metric surrogate.
-/
namespace FSS1986

open Finset
open scoped BigOperators Classical

def compWord {α : Type*} (w : α → Bool) : α → Bool := fun v => !w v

def ComplementSelector {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (α → Bool)) : Prop := ∀ w, w ∈ H ↔ compWord w ∉ H

@[simp] theorem compWord_involutive {α : Type*} (w : α → Bool) :
    compWord (compWord w) = w := by
  funext v
  cases h : w v <;> simp [compWord,h]

def cyc {l : ℕ} (s : Fin l) (t : ℕ) : Fin l :=
  ⟨(s.val + t) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

noncomputable def run {l : ℕ} (s : Fin l) (k : ℕ) : Finset (Fin l) :=
  (range k).image (cyc s)

def CubeAgree {l : ℕ} (k : ℕ) (A : Finset (Fin l → Bool)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ s : Fin l, ∀ i ∈ run s k, x i = y i

def IntervalFace {l : ℕ} (k : ℕ) (A : Finset (Fin l → Bool)) : Prop :=
  ∃ s : Fin l, ∃ c : Fin l → Bool, ∀ w, w ∈ A ↔ ∀ i ∈ run s k, w i = c i

abbrev Word {l : ℕ} (V : Fin l → Type*) := ∀ i, V i → Bool
abbrev Input {l : ℕ} (V : Fin l → Type*) (head : ∀ i, V i) :=
  ∀ i, {v : V i // v ≠ head i} → Bool

def blockAgree {l : ℕ} {V : Fin l → Type*} (x y : Word V) (i : Fin l) :
    Prop := ∃ v : V i, x i v = y i v

def CyclicAgree {l : ℕ} {V : Fin l → Type*}
    (k : ℕ) (F : Finset (Word V)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∃ s : Fin l, ∀ i ∈ run s k, blockAgree x y i

noncomputable def agreeSet {l : ℕ} {V : Fin l → Type*}
    (x y : Word V) : Finset (Fin l) :=
  univ.filter (blockAgree x y)

def ArbitraryAgree {l : ℕ} {V : Fin l → Type*}
    (k : ℕ) (F : Finset (Word V)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, k ≤ (agreeSet x y).card

/-- Exact sharp Theorem 1 cardinality, written without truncated arithmetic:
F.card * 2^k = 2^(sum of all block sizes). -/
def CyclicMax {l : ℕ} {V : Fin l → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (k : ℕ) (F : Finset (Word V)) : Prop :=
  CyclicAgree k F ∧ F.card * 2^k = Fintype.card (Word V)

/-- Toggle the bit b iff a is true. -/
def flipBit (a b : Bool) : Bool := if a then !b else b

@[simp] theorem flipBit_self_cancel (a b : Bool) : flipBit a (flipBit a b) = b := by
  cases a <;> cases b <;> rfl

theorem flipBit_eq_iff (a b c : Bool) : flipBit a b = flipBit a c ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem flipBit_cross_eq (a a' b b' : Bool) (h : a ≠ a') :
    flipBit a b = flipBit a' b' ↔ b ≠ b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [flipBit]

section Encoding

variable {l : ℕ} {V : Fin l → Type*} [∀ i, DecidableEq (V i)]
variable (head : ∀ i, V i)

def orient (w : Word V) : Fin l → Bool := fun i => w i (head i)

def input (w : Word V) : Input V head :=
  fun i v => flipBit (orient head w i) (w i v.1)

def assemble (x : Input V head) (a : Fin l → Bool) : Word V :=
  fun i v => if h : v = head i then a i else flipBit (a i) (x i ⟨v,h⟩)

@[simp] theorem orient_assemble (x : Input V head) (a : Fin l → Bool) :
    orient head (assemble head x a) = a := by
  funext i
  simp [orient,assemble]

@[simp] theorem input_assemble (x : Input V head) (a : Fin l → Bool) :
    input head (assemble head x a) = x := by
  funext i v
  simp [input,assemble,v.property]

@[simp] theorem assemble_input_orient (w : Word V) :
    assemble head (input head w) (orient head w) = w := by
  funext i v
  by_cases hv : v = head i
  · subst v
    simp [assemble,orient]
  · simp [assemble,input,hv]

def wordEquiv : (Input V head × (Fin l → Bool)) ≃ Word V where
  toFun p := assemble head p.1 p.2
  invFun w := (input head w,orient head w)
  left_inv p := by rcases p with ⟨x,a⟩; simp
  right_inv := assemble_input_orient head

theorem assemble_pair_injective :
    Function.Injective (fun p : Input V head × (Fin l → Bool) =>
      assemble head p.1 p.2) := (wordEquiv head).injective

theorem blockAgree_assemble (x y : Input V head) (a b : Fin l → Bool)
    (i : Fin l) : blockAgree (assemble head x a) (assemble head y b) i ↔
      x i ≠ y i ∨ a i = b i := by
  classical
  by_cases hab : a i = b i
  · constructor
    · intro _; exact Or.inr hab
    · intro _
      refine ⟨head i,?_⟩
      simpa [assemble] using hab
  · by_cases hxy : x i = y i
    · constructor
      · rintro ⟨v,hv⟩
        by_cases he : v = head i
        · exact (hab (by simpa [assemble,he] using hv)).elim
        · have hv' : flipBit (a i) (x i ⟨v,he⟩) =
                flipBit (b i) (y i ⟨v,he⟩) := by simpa [assemble,he] using hv
          have hne := (flipBit_cross_eq _ _ _ _ hab).mp hv'
          exact (hne (congrFun hxy ⟨v,he⟩)).elim
      · intro h
        exact (h.elim (fun hh => hh hxy) hab).elim
    · obtain ⟨v,hv⟩ := Function.ne_iff.mp hxy
      constructor
      · intro _; exact Or.inl (Function.ne_iff.mpr ⟨v,hv⟩)
      · intro _
        refine ⟨v.1,?_⟩
        simpa [assemble,v.property] using (flipBit_cross_eq _ _ _ _ hab).2 hv

end Encoding

section Fibres

variable {l : ℕ} {V : Fin l → Type*} [∀ i, DecidableEq (V i)]
variable [∀ i, Fintype (V i)] (head : ∀ i, V i)

noncomputable def slice (F : Finset (Word V)) (x : Input V head) :
    Finset (Fin l → Bool) :=
  univ.filter (fun a => assemble head x a ∈ F)

@[simp] theorem mem_slice {F : Finset (Word V)} {x : Input V head}
    {a : Fin l → Bool} : a ∈ slice head F x ↔ assemble head x a ∈ F := by
  simp [slice]

theorem word_card_eq : Fintype.card (Word V) =
    Fintype.card (Input V head) * 2^l := by
  rw [← Fintype.card_congr (wordEquiv head), Fintype.card_prod,
    Fintype.card_pi_const]
  simp

theorem card_slices (F : Finset (Word V)) :
    F.card = ∑ x : Input V head, (slice head F x).card := by
  classical
  let S : Finset (Σ x : Input V head, Fin l→Bool) :=
    univ.sigma (slice head F)
  let f : (Σ x : Input V head, Fin l→Bool) → Word V :=
    fun p=>assemble head p.1 p.2
  have hinj : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have he : assemble head x a=assemble head y b := h
    have hx:=congrArg (input head) he
    have ha:=congrArg (orient head) he
    simp only [input_assemble] at hx
    simp only [orient_assemble] at ha
    subst y; subst b; rfl
  have heq : S.image f=F := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨x,a⟩,hxa,he⟩:=mem_image.mp hw
      have ha : a∈slice head F x := (mem_sigma.mp hxa).2
      have hf : assemble head x a∈F := (mem_slice head).mp ha
      exact he ▸ hf
    · intro hw
      refine mem_image.mpr ⟨⟨input head w,orient head w⟩,?_,?_⟩
      · apply mem_sigma.mpr
        exact ⟨mem_univ _,by simpa using hw⟩
      · exact assemble_input_orient head w
  calc
    F.card=(S.image f).card:=congrArg Finset.card heq.symm
    _=S.card:=card_image_of_injective _ hinj
    _=∑x:Input V head,(slice head F x).card:=by
      simp only [S,Finset.card_sigma]


theorem slice_cubeAgree {k : ℕ} {F : Finset (Word V)}
    (hF : CyclicAgree k F) (x : Input V head) : CubeAgree k (slice head F x) := by
  intro a ha b hb
  obtain ⟨s,hs⟩ := hF _ ((mem_slice head).mp ha) _ ((mem_slice head).mp hb)
  refine ⟨s,fun i hi => ?_⟩
  simpa [blockAgree_assemble] using hs i hi

theorem slice_card_eq_of_cyclicMax {k : ℕ} {F : Finset (Word V)}
    (hkl : k ≤ l) (hF : CyclicMax k F)
    (hbound : ∀ x : Input V head, (slice head F x).card ≤ 2^(l-k)) :
    ∀ x : Input V head, (slice head F x).card = 2^(l-k) := by
  classical
  have hcard : F.card = Fintype.card (Input V head) * 2^(l-k) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^k)
    rw [hF.2,word_card_eq head,Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hkl]
  intro x
  apply le_antisymm (hbound x)
  by_contra! hx
  have hstrict : (∑ y : Input V head, (slice head F y).card) <
      ∑ _y : Input V head, 2^(l-k) := by
    exact Finset.sum_lt_sum (fun i _ => hbound i) ⟨x,mem_univ _,hx⟩
  rw [← card_slices head,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hstrict
  exact (lt_irrefl _ hstrict)

end Fibres

/-- Literal block pair word, used for product selectors on two blocks. -/
def pairWord {l : ℕ} {V : Fin l → Type*} (a b : Fin l) (w : Word V) :
    V a ⊕ V b → Bool := Sum.elim (w a) (w b)

/-- Parametric middle-range classification, all original blocks present. -/
def MiddleShape {l : ℕ} {V : Fin l → Type*} [∀ i,Fintype (V i)]
    [∀ i,DecidableEq (V i)] (k : ℕ) (F : Finset (Word V)) : Prop :=
  ∃ s : Fin l, ∃ H : ∀ i, Finset (V i → Bool),
  ∃ G : Finset (V s ⊕ V (cyc s k) → Bool),
    (∀ i ∈ run (cyc s 1) (k-1),ComplementSelector (H i)) ∧
    ComplementSelector G ∧
    ∀ w, w ∈ F ↔ (∀ i ∈ run (cyc s 1) (k-1),w i ∈ H i) ∧
      pairWord s (cyc s k) w ∈ G

/-- A literal independent selector on each block. -/
def FullProductShape {l : ℕ} {V : Fin l → Type*} [∀ i,Fintype (V i)]
    [∀ i,DecidableEq (V i)] (F : Finset (Word V)) : Prop :=
  ∃ H : ∀ i,Finset (V i → Bool), (∀i,ComplementSelector (H i)) ∧
    ∀ w,w∈F ↔ ∀i,w i∈H i

end FSS1986
