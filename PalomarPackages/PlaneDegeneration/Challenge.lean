module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace PlaneDeg
/-- Finite projective plane of order q, stated by the incidence axioms and standard order counts.
An affine plane is the deletion of one line and all its points. -/
structure Plane (P L : Type) [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] where
  q : ℕ
  q_ge : 2 ≤ q
  pts : L → Finset P
  line_card : ∀ l, (pts l).card = q+1
  point_card : Fintype.card P = q^2+q+1
  through_card : ∀ x : P, (Finset.univ.filter fun l : L => x ∈ pts l).card = q+1
  join_exists : ∀ x y : P, x ≠ y → ∃ l : L, x ∈ pts l ∧ y ∈ pts l
  join_unique : ∀ x y : P, x ≠ y → ∀ l m : L,
    x ∈ pts l → y ∈ pts l → x ∈ pts m → y ∈ pts m → l = m
  meet_exists : ∀ l m : L, l ≠ m → ∃ x : P, x ∈ pts l ∧ x ∈ pts m

def weakLE (M N : Matroid P) : Prop := ∀ I : Set P, M.Indep I → N.Indep I

def maxBelow (M N : Matroid P) : Prop :=
  N.E = M.E ∧ weakLE N M ∧ N ≠ M ∧
  ∀ K : Matroid P, K.E = M.E → weakLE N K → weakLE K M → K ≠ M → K = N

inductive Tag (P L : Type)
  | uniform
  | loop (x : P)
  | line (l : L)
  | coloop (x : P)

namespace Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L)

def visible (inf : Option L) : Finset P :=
  match inf with
  | none => Finset.univ
  | some i => Finset.univ \ G.pts i

def active (inf : Option L) (l : L) : Prop := inf ≠ some l

def slice (inf : Option L) (l : L) : Finset P := G.pts l ∩ G.visible inf

def valid (inf : Option L) : Prop := inf = none ∨ 3 ≤ G.q

def collinear (inf : Option L) (x y z : P) : Prop :=
  ∃ l : L, active inf l ∧ x ∈ G.slice inf l ∧ y ∈ G.slice inf l ∧ z ∈ G.slice inf l

def origIndep (inf : Option L) (I : Finset P) : Prop :=
  I ⊆ G.visible inf ∧ (I.card ≤ 2 ∨ I.card = 3 ∧
    ∀ l : L, active inf l → ¬ I ⊆ G.slice inf l)

def orig (inf : Option L) (M : Matroid P) : Prop :=
  M.E = (G.visible inf : Set P) ∧ ∀ I : Finset P, M.Indep (I : Set P) ↔ G.origIndep inf I

def tagValid (inf : Option L) : Tag P L → Prop
  | .uniform => True
  | .loop x => x ∈ G.visible inf
  | .line l => active inf l
  | .coloop x => x ∈ G.visible inf

def tagIndep (inf : Option L) (t : Tag P L) (I : Finset P) : Prop :=
  I ⊆ G.visible inf ∧ match t with
  | .uniform => I.card ≤ 2
  | .loop x => x ∉ I ∧ G.origIndep inf I
  | .line l => (I ∩ G.slice inf l).card ≤ 2 ∧ (I \ G.slice inf l).card ≤ 1
  | .coloop x => (I.erase x).card ≤ 2 ∧ ∀ y ∈ I.erase x, ∀ z ∈ I.erase x,
      y ≠ z → ¬ G.collinear inf x y z

def isTag (inf : Option L) (t : Tag P L) (N : Matroid P) : Prop :=
  N.E = (G.visible inf : Set P) ∧ ∀ I : Finset P, N.Indep (I : Set P) ↔ G.tagIndep inf t I

def candidate (inf : Option L) (N : Matroid P) : Prop :=
  ∃ t : Tag P L, G.tagValid inf t ∧ G.isTag inf t N

/-- A colouring of the visible points, no line containing a rainbow triple. -/
def rainbowFree (inf : Option L) (c : P → Fin 3) : Prop :=
  ∀ l : L, active inf l → ∀ x ∈ G.slice inf l, ∀ y ∈ G.slice inf l,
    ∀ z ∈ G.slice inf l, c x = c y ∨ c x = c z ∨ c y = c z

def usesAll (inf : Option L) (c : P → Fin 3) : Prop :=
  ∀ i : Fin 3, ∃ x ∈ G.visible inf, c x = i

def colorClass (inf : Option L) (c : P → Fin 3) (i : Fin 3) : Finset P :=
  (G.visible inf).filter fun x => c x = i

def colorShape (inf : Option L) (c : P → Fin 3) : Prop :=
  (∃ x ∈ G.visible inf, G.colorClass inf c (c x) = {x}) ∨
  ∃ l : L, active inf l ∧ ∃ i : Fin 3,
    G.colorClass inf c i = G.visible inf \ G.slice inf l

end Plane

variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- The four prescribed families are exactly the maximal proper weak degenerations
of every finite projective plane and every finite affine plane with lines of size
at least three. The number counts labelled matroids, not isomorphism classes. -/
theorem liwski_mohammadi_prebet_conjecture_7_5
    (G : Plane P L) (inf : Option L) (hv : G.valid inf) :
    (∃ M : Matroid P, G.orig inf M) ∧
    (∀ t : Tag P L, G.tagValid inf t → ∃ N : Matroid P, G.isTag inf t N) ∧
    ∀ M : Matroid P, G.orig inf M →
      (∀ N : Matroid P, maxBelow M N ↔ G.candidate inf N) ∧
      Nat.card {N : Matroid P // maxBelow M N} =
        if inf.isSome then 3*G.q^2+G.q+1 else 3*(G.q^2+G.q+1)+1 := by sorry

/-- Exact classification of the order-two affine geometry, if the term
"affine plane" is interpreted literally to include lines of size two. -/
theorem liwski_mohammadi_prebet_affine_order_two
    (G : Plane P L) (i : L) (hq : G.q=2) :
    (∃ M : Matroid P, G.orig (some i) M) ∧
    ∀ M : Matroid P, G.orig (some i) M →
      (∀ N : Matroid P, maxBelow M N ↔
        ∃ x∈G.visible (some i), G.isTag (some i) (.coloop x) N) ∧
      Nat.card {N : Matroid P // maxBelow M N}=4 := by sorry
end PlaneDeg
