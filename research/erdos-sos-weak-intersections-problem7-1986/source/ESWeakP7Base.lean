module
public import ESWeakBase
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- Independence in the actual finite uniform graph. -/
def Independent {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (I:Finset α) : Prop :=
  ∀ E∈G, ¬E⊆I

def edgeCount {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) : ℕ :=
  (G.filter (·⊆S)).card

def restrictGraph {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) :
    Finset (Finset α) := G.filter (·⊆S)

def neighbors {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) (v:α) : Finset α :=
  S.filter (fun u=>u≠v ∧ ({u,v}:Finset α)∈G)

def triangleCount {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) : ℕ :=
  ((S.powersetCard 3).filter (fun T=>T.powersetCard 2⊆G)).card

/-- Fixed initial level, chosen generously for the elementary integer
power inequalities. The ground has exactly m consecutive levels. -/
def firstLevel : ℕ := 128

abbrev Vertex (m:ℕ) := Σ i:Fin m, Fin (2^(16*(firstLevel+i.val)))

def level {m:ℕ} (v:Vertex m) : ℕ := firstLevel+v.1.val

def levelPart (m i:ℕ) : Finset (Vertex m) :=
  univ.filter (fun v=>level v=i)

def slab (m L:ℕ) : Finset (Vertex m) :=
  univ.filter (fun v=>L≤level v ∧ level v<2*L)

/-- Positive dyadic vertex weights, rescaled from the human proof.
Each whole level has squared-weight mass one. -/
def weight {m:ℕ} (v:Vertex m) : ℚ := 1/(2:ℚ)^(8*level v)

def weightSum {m:ℕ} (S:Finset (Vertex m)) : ℚ := ∑ v∈S,weight v

def slabUnit (L:ℕ) : ℕ := 2^(16*L)

def slabProb (L:ℕ) : ℚ := (L:ℚ)/(2:ℚ)^(8*L)

/-- Uniform exact good event. Squares and Nat.sqrt replace informal
real square roots; all random-graph constraints are finite. -/
def Good (m:ℕ) (G:Finset (Finset (Vertex m))) : Prop :=
  Uniform 2 G ∧
  (∀ u v:Vertex m, level u≤level v → 2*level u<level v →
    ({u,v}:Finset (Vertex m))∉G) ∧
  (∀ L≥firstLevel,∀ U⊆slab m L,
    (edgeCount G U:ℚ)≤64*(slabProb L*(U.card:ℚ)^2+(L:ℚ)*U.card)) ∧
  (∀ L≥firstLevel,∀ U⊆slab m L,L^2*U.card≤slabUnit L →
    edgeCount G U≤128*U.card*(U.card.sqrt+1)) ∧
  (∀ L≥firstLevel,∀ I⊆slab m L, Independent G I → weightSum I<512)

def HeredSqrt {α:Type*} [DecidableEq α] [Fintype α]
    (C:ℕ) (G:Finset (Finset α)) : Prop :=
  ∀ S:Finset α,∃ I⊆S,Independent G I ∧ S.card≤C^2*I.card^2

/-- The proof target is actual finite vertex subsets, arbitrary induced
subsets, and the same literal weak intersection predicate as the paper. -/
def P7CounterexampleStatement : Prop :=
  ∃ C:ℕ,0<C ∧ ∀ t:ℕ,0<t → ∃ n:ℕ,t≤n ∧
    ∃ G F:Finset (Finset (Fin n)),Uniform 2 G ∧ HeredSqrt C G ∧
      WeakOK G F ∧ t*2^n≤2*t*F.card+2^n

lemma level_ge {m:ℕ} (v:Vertex m) : firstLevel≤level v := by simp [level]

lemma level_lt {m:ℕ} (v:Vertex m) : level v<firstLevel+m := by
  have h:=v.1.isLt
  simp only [level]
  omega

lemma weight_pos {m:ℕ} (v:Vertex m) : 0<weight v := by
  unfold weight
  exact div_pos (by norm_num) (pow_pos (by norm_num : (0:ℚ)<2) _)

lemma weightSum_nonneg {m:ℕ} (S:Finset (Vertex m)) : 0≤weightSum S := by
  unfold weightSum
  exact sum_nonneg fun _ _=> (weight_pos _).le

lemma weightSum_mono {m:ℕ} {A B:Finset (Vertex m)} (h:A⊆B) :
    weightSum A≤weightSum B := by
  unfold weightSum
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>(weight_pos _).le)

lemma independent_subset {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    {I J:Finset α} (hI:Independent G I) (hJI:J⊆I) : Independent G J := by
  intro E hE he
  exact hI E hE (he.trans hJI)

lemma independent_single {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (a:α) : Independent G {a} := by
  intro E hE he
  have hh:=card_le_card he
  rw [hU E hE,card_singleton] at hh
  omega

lemma edgeCount_mono {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    {A B:Finset α} (h:A⊆B) : edgeCount G A≤edgeCount G B := by
  apply card_le_card
  intro E hE
  have hh:=mem_filter.mp hE
  exact mem_filter.mpr ⟨hh.1,hh.2.trans h⟩

lemma restrict_uniform {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hG:Uniform 2 G) (A:Finset α) : Uniform 2 (restrictGraph G A) := by
  intro E hE
  exact hG E (mem_filter.mp hE).1

lemma independent_restrict {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    {A I:Finset α} (hIA:I⊆A) (hI:Independent (restrictGraph G A) I) :
    Independent G I := by
  intro E hE he
  exact hI E (mem_filter.mpr ⟨hE,he.trans hIA⟩) he

lemma mem_slab {m L:ℕ} {u:Vertex m} : u∈slab m L↔L≤level u ∧ level u<2*L := by
  simp [slab]

lemma mem_levelPart {m i:ℕ} {u:Vertex m} : u∈levelPart m i↔level u=i := by
  simp [levelPart]

end ErdosSos1986.P7
